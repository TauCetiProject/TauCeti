/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Operations

/-!
# Orders of rank two

Two facts about orders in quadratic algebras, used for orders cut out of a quadratic algebra by
an embedding into a larger algebra.

*Conjugation.* Let `R` be integrally closed in `K`. If an element `x` of an `R`-subalgebra `Λ` of
the quadratic algebra `QuadraticAlgebra K a b` is integral over `R`, then its trace lies in `R` and
its conjugate `star x = trace x - x` lies in `Λ`. Hence every order of a quadratic algebra is
stable under conjugation.

*Conductors.* Let `𝒪` be an `R`-submodule of an `R`-algebra `A`, free with a basis `1, θ`. Every
`R`-submodule `M` with `R · 1 ≤ M ≤ 𝒪`, in particular every subalgebra of `𝒪`, has the form
`M = R · 1 + 𝔣 𝒪` for exactly one ideal `𝔣` of `R`: the conductor `𝔣 = {r ∈ R | r 𝒪 ⊆ M}`, the
colon ideal `(M : 𝒪)`. For `R = ℤ` and `𝒪` the ring of integers of a quadratic field this is the
classical description `ℤ + f 𝒪` of its orders, with `𝔣 = (f)`.

## Main results

* `TauCeti.QuadraticAlgebra.star_mem_of_isIntegral`: an integral element of a subalgebra of a
  quadratic algebra has its conjugate in the subalgebra.
* `Submodule.eq_repr_smul_one_add`: an element of `𝒪` is `c₀ + c₁ θ` in coordinates for a basis
  `1, θ` of `𝒪`.
* `Submodule.repr_one_mem_colon`: the second coordinate of an element of `M ∩ 𝒪` lies in
  `(M : 𝒪)` when `M` contains `1`.
* `Submodule.eq_one_sup_colon_smul`: an `R`-submodule between `R · 1` and `𝒪` is
  `R · 1 + (M : 𝒪) 𝒪`.
* `Submodule.colon_eq_of_eq_one_sup_smul`: the ideal in such a description is the conductor.
* `Submodule.existsUnique_eq_one_sup_smul`: existence and uniqueness of the conductor.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, Lemma 7.2.
-/

public section

namespace TauCeti.QuadraticAlgebra

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]
  {a b : K}

/-- **Quadratic orders are stable under conjugation.** Let `R` be integrally closed in `K`. If `x`
lies in an `R`-subalgebra `Λ` of `QuadraticAlgebra K a b` and is integral over `R`, then so does
its conjugate `star x = trace x - x`, as the trace of `x` lies in `R`. -/
theorem star_mem_of_isIntegral {Λ : Subalgebra R (QuadraticAlgebra K a b)}
    {x : QuadraticAlgebra K a b} (hint : IsIntegral R x) (hx : x ∈ Λ) : star x ∈ Λ := by
  obtain ⟨t, ht⟩ := _root_.QuadraticAlgebra.trace_mem_range_of_isIntegral hint
  rw [_root_.QuadraticAlgebra.star_eq, ← ht, ← IsScalarTower.algebraMap_apply]
  exact Λ.sub_mem (Λ.algebraMap_mem t) hx

end TauCeti.QuadraticAlgebra

namespace Submodule

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {M 𝒪 : Submodule R A}

/-- An element of `𝒪` is `c₀ + c₁ θ` in coordinates for a basis `1, θ` of `𝒪`. -/
theorem eq_repr_smul_one_add (b : Module.Basis (Fin 2) R 𝒪) (hb : (b 0 : A) = 1) {n : A}
    (hn : n ∈ 𝒪) : n = b.repr ⟨n, hn⟩ 0 • (1 : A) + b.repr ⟨n, hn⟩ 1 • (b 1 : A) := by
  have h := congrArg Subtype.val (b.sum_repr ⟨n, hn⟩)
  rw [Fin.sum_univ_two] at h
  simpa [hb] using h.symm

/-- In a basis `1, θ` of `𝒪`, the second coordinate of any element of `𝒪` lying in a submodule
`M` containing `1` belongs to the colon ideal `(M : 𝒪)`. -/
theorem repr_one_mem_colon (M : Submodule R A) {𝒪 : Submodule R A}
    (b : Module.Basis (Fin 2) R 𝒪) (hb : (b 0 : A) = 1) (h1 : 1 ≤ M)
    {m : A} (hm : m ∈ M) (hn : m ∈ 𝒪) :
    b.repr ⟨m, hn⟩ 1 ∈ M.colon (𝒪 : Set A) := by
  set c₀ := b.repr ⟨m, hn⟩ 0
  set c₁ := b.repr ⟨m, hn⟩ 1
  have hθ : c₁ • (b 1 : A) ∈ M := by
    have := M.sub_mem hm (M.smul_mem c₀ (one_le.mp h1))
    rwa [eq_repr_smul_one_add b hb hn, add_sub_cancel_left] at this
  refine mem_colon.2 fun n hn' => ?_
  rw [eq_repr_smul_one_add b hb hn', smul_add, smul_comm c₁ (b.repr ⟨n, hn'⟩ 1)]
  exact M.add_mem (M.smul_mem _ (M.smul_mem _ (one_le.mp h1))) (M.smul_mem _ hθ)

/-- **Every intermediate module of a rank-two order is `R + 𝔣 𝒪`.** Let `𝒪` be an `R`-submodule
of `A` with a basis whose first vector is `1`. An `R`-submodule `M` with `R · 1 ≤ M ≤ 𝒪` is
`R · 1 + 𝔣 𝒪` for its conductor `𝔣 = (M : 𝒪) = {r ∈ R | r 𝒪 ⊆ M}`. -/
theorem eq_one_sup_colon_smul (b : Module.Basis (Fin 2) R 𝒪) (hb : (b 0 : A) = 1)
    (h1 : 1 ≤ M) (hM : M ≤ 𝒪) : M = 1 ⊔ M.colon (𝒪 : Set A) • 𝒪 := by
  have hone (r : R) : r • (1 : A) ∈ (1 : Submodule R A) := smul_mem _ r (one_le.1 le_rfl)
  refine le_antisymm (fun m hm => ?_) (sup_le h1 (smul_le.2 fun r hr n hn => mem_colon.1 hr n hn))
  have hcolon := M.repr_one_mem_colon b hb h1 hm (hM hm)
  rw [eq_repr_smul_one_add b hb (hM hm)]
  exact add_mem (mem_sup_left (hone _)) (mem_sup_right (smul_mem_smul hcolon (b 1).property))

/-- **The conductor is determined by the order.** Let `𝒪` be an `R`-submodule of `A` with a basis
whose first vector is `1`. If `M = R · 1 + 𝔣 𝒪` for an ideal `𝔣` of `R`, then `𝔣` is the conductor
`(M : 𝒪)`. -/
theorem colon_eq_of_eq_one_sup_smul (b : Module.Basis (Fin 2) R 𝒪) (hb : (b 0 : A) = 1)
    {𝔣 : Ideal R} (h : M = 1 ⊔ 𝔣 • 𝒪) : M.colon (𝒪 : Set A) = 𝔣 := by
  refine le_antisymm (fun r hr => ?_) fun r hr => mem_colon.2 fun n hn => ?_
  · -- write `r θ = s + y` with `y ∈ 𝔣 𝒪`; the `θ`-coordinate of `y` is then `r`
    have hrθ : r • (b 1 : A) ∈ 1 ⊔ 𝔣 • 𝒪 := h ▸ mem_colon.1 hr _ (b 1).property
    obtain ⟨u, hu, y, hy, huy⟩ := mem_sup.1 hrθ
    obtain ⟨s, rfl⟩ := mem_one.1 hu
    have hy𝒪 : y ∈ 𝒪 := smul_le_right hy
    have hy' : (⟨y, hy𝒪⟩ : ↥𝒪) ∈ 𝔣 • (⊤ : Submodule R 𝒪) :=
      (Submodule.mem_smul_top_iff 𝔣 𝒪 ⟨y, hy𝒪⟩).2 hy
    have hsum : (⟨y, hy𝒪⟩ : ↥𝒪) = r • b 1 - s • b 0 := by
      ext
      simp [hb, ← huy, Algebra.algebraMap_eq_smul_one]
    simpa [hsum] using b.mem_smul_top_iff.1 hy' 1
  · rw [h]
    exact mem_sup_right (smul_mem_smul hr hn)

/-- **Existence and uniqueness of the conductor.** Let `𝒪` be an `R`-submodule of `A` with a basis
whose first vector is `1`. An `R`-submodule `M` with `R · 1 ≤ M ≤ 𝒪` is `R · 1 + 𝔣 𝒪` for exactly
one ideal `𝔣` of `R`. -/
theorem existsUnique_eq_one_sup_smul (b : Module.Basis (Fin 2) R 𝒪) (hb : (b 0 : A) = 1)
    (h1 : 1 ≤ M) (hM : M ≤ 𝒪) : ∃! 𝔣 : Ideal R, M = 1 ⊔ 𝔣 • 𝒪 :=
  ⟨_, eq_one_sup_colon_smul b hb h1 hM, fun _ h => (colon_eq_of_eq_one_sup_smul b hb h).symm⟩

end Submodule
