/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Coefficients in a topological basis

In an adically complete module with a topological basis, the coefficient families are exactly
those of finite support modulo every power of the ideal. This lets one divide by a scalar
coefficientwise when division on its image is continuous for the adic topology.
-/

public section

namespace TauCeti.AdicBasis

open Filter Submodule

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
  (c : AdicBasis ι I M)

include c in
/-- Each basis vector presents the coefficient ring as a retract of the module,
so the coefficient ring is adically complete if the module is. -/
theorem isAdicComplete_base [IsAdicComplete I M] (i : ι) : IsAdicComplete I A := by
  have h : Function.LeftInverse (c.coord i) (LinearMap.toSpanSingleton A M (c.b i)) :=
    fun a ↦ by simp
  exact
    { toIsHausdorff := .of_injective I _ h.injective
      toIsPrecomplete := .of_surjective I _ h.surjective }

/-- Outside a finite set all coordinates of `x` lie in `I ^ n`. -/
theorem eventually_coord_mem_pow (x : M) (n : ℕ) :
    ∀ᶠ i in cofinite, c.coord i x ∈ I ^ n := by
  obtain ⟨F, -, -, h⟩ := c.exists_monotone_coord_support (κ := fun _ ↦ Unit) (fun _ _ ↦ x)
  exact eventually_cofinite.mpr ((F n).finite_toSet.subset fun i hi ↦
    Classical.byContradiction fun h' ↦ hi (h n () i h'))

/-- An adically vanishing family gives the coefficients of a unique vector. -/
theorem existsUnique_of_eventually_mem_pow [IsAdicComplete I M]
    (a : ι → A) (ha : ∀ n : ℕ, ∀ᶠ i in cofinite, a i ∈ I ^ n) :
    ∃! x : M, ∀ i, c.coord i x = a i := by
  classical
  let F (n : ℕ) := (eventually_cofinite.mp (ha n)).toFinset
  let f (n : ℕ) := ∑ i ∈ F n, Finsupp.single i (a i)
  have hf (n : ℕ) (i : ι) : f n i - a i ∈ I ^ n := by
    by_cases h : a i ∈ I ^ n <;> simp [f, F, Finsupp.single_apply, h]
  have hc : ∀ {m n}, m ≤ n → Finsupp.linearCombination A c.b (f m) ≡
      Finsupp.linearCombination A c.b (f n) [SMOD (I ^ m • ⊤ : Submodule A M)] := by
    intro m n h
    refine SModEq.sub_mem.mpr (c.mem_of_coord le_rfl fun i ↦ smul_mem_smul ?_ mem_top)
    rw [map_sub, c.dual, c.dual, ← sub_sub_sub_cancel_right _ _ (a i)]
    exact sub_mem (hf m i) (Ideal.pow_le_pow_right h (hf n i))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) _ hc
  have hx' (i : ι) : c.coord i x = a i := by
    have := c.isAdicComplete_base i
    refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← sub_add_sub_cancel _ (f n i)]
    exact add_mem (c.coord_sub_mem_pow (SModEq.sub_mem.mp (hx n).symm) i) (hf n i)
  exact ⟨x, hx', fun _ hy ↦ c.eq_of_forall_coord_eq fun i ↦ (hy i).trans (hx' i).symm⟩

/-- Divide a vector coefficientwise by scalars admitting a common multiple
`d` for which division on its image is continuous. The common bound guarantees
that the quotient coefficients still tend to zero. -/
theorem exists_mul_coord_iff [IsAdicComplete I M] {d : A}
    (hd : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k)
    (b : ι → A) (hb : ∀ i, b i ∣ d) (x : M) :
    (∃ y, ∀ i, c.coord i x = b i * c.coord i y) ↔ ∀ i, b i ∣ c.coord i x := by
  constructor
  · rintro ⟨y, hy⟩ i
    exact ⟨c.coord i y, hy i⟩
  intro hx
  choose a ha using hx
  have h (k : ℕ) : ∀ᶠ i in cofinite, a i ∈ I ^ k := by
    obtain ⟨l, hl⟩ := hd k
    refine (c.eventually_coord_mem_pow x l).mono fun i hi ↦ hl _ ?_
    obtain ⟨z, hz⟩ := hb i
    rw [hz, mul_comm (b i), mul_assoc, ← ha]
    exact Ideal.mul_mem_left _ _ hi
  obtain ⟨y, hy, -⟩ := c.existsUnique_of_eventually_mem_pow a h
  exact ⟨y, fun i ↦ by rw [hy, ha]⟩

/-- Two linear maps to a separated module agree if they agree on the basis vectors. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module A N] [IsHausdorff I N]
    {f g : M →ₗ[A] N} (h : ∀ i, f (c.b i) = g (c.b i)) : f = g := by
  ext x
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  exact c.mem_of_coord (smul_top_le_comap_smul_top (I ^ n) (f - g))
    (fun i ↦ by simp [Submodule.mem_comap, map_smul, h]) (y := x)

include c in
/-- A nonzerodivisor acts injectively on an adically separated module with a
topological basis. -/
theorem isSMulRegular [IsHausdorff I M] {d : A} (hd : IsLeftRegular d) :
    IsSMulRegular M d := by
  intro x y h
  refine c.eq_of_forall_coord_eq fun i ↦ hd ?_
  simpa only [map_smul, smul_eq_mul] using congrArg (c.coord i) h

end TauCeti.AdicBasis
