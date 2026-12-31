/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Orbits of units modulo a lattice

Let `R` be a ring with finite quotients and `K` its fraction field, for example an order of a number
field and that number field. For a nonzero `R`-submodule `Λ` of `K` and `t ∈ K`, some nonzero
`b ∈ R` multiplies `t` into `Λ`. So the class of `γ t` modulo `Λ`, for a unit `γ` of `R`, depends
only on `γ` modulo `b`, and the orbit of `t` under a group of units has finitely many classes
modulo `Λ`.

## Main results

* `Subgroup.exists_fin_representatives_smul`: the classes of `Γ t` modulo `Λ` have a finite family
  of representatives.
-/

public section

open scoped nonZeroDivisors

/-- **The `Γ`-orbit of `t` modulo a lattice is finite.** If `Λ ≠ 0`, finitely many `t'_i ∈ Γ t`
represent the classes of `Γ t` modulo `Λ`, each class once. Here `Λ` is a submodule of the fraction
field of a ring `R` with finite quotients, such as an order of a number field, and `Γ` is a group of
units of `R`. -/
theorem Subgroup.exists_fin_representatives_smul {R K : Type*} [CommRing R]
    [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K] (Γ : Subgroup Rˣ)
    {Λ : Submodule R K} (hΛ : Λ ≠ ⊥) (t : K) :
    ∃ (n : ℕ) (t' : Fin n → K), (∀ i, ∃ γ ∈ Γ, t' i = γ • t) ∧
      (∀ γ ∈ Γ, ∃ i, γ • t - t' i ∈ Λ) ∧ ∀ i j, t' i - t' j ∈ Λ → i = j := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΛ
  -- A nonzero `b : R` multiplies `t` into `Λ`, so `γ t` modulo `Λ` depends on `γ` modulo `b`.
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ (t / l)
  have hbt : b.val • t ∈ Λ := by
    have : b.val • t = a • l := by
      rw [Algebra.smul_def, Algebra.smul_def, ← hab]
      field_simp
    exact this ▸ Λ.smul_mem a hl
  let g : Γ → K ⧸ Λ := fun γ ↦ Λ.mkQ (γ • t)
  choose r hr using fun q : Set.range g ↦ q.property
  have hg (γ γ' : Γ) : g γ = g γ' ↔ γ • t - γ' • t ∈ Λ := Submodule.Quotient.eq Λ
  have : Finite (R ⧸ Ideal.span {b.val}) := Ring.HasFiniteQuotients.finiteQuotient (by simp)
  have : Finite (Set.range g) := by
    refine .of_injective (fun q ↦ Ideal.Quotient.mk (Ideal.span {b.val}) (r q).val) fun q q' h ↦ ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    refine Subtype.ext ?_
    rw [← hr q, ← hr q', hg]
    have : r q • t - r q' • t = c • b.val • t := by
      rw [Subgroup.smul_def, Subgroup.smul_def, Units.smul_def, Units.smul_def, ← sub_smul, hc,
        mul_comm, mul_smul]
    exact this ▸ Λ.smul_mem c hbt
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range g)
  refine ⟨n, fun i ↦ r (e.symm i) • t, fun i ↦ ⟨_, (r (e.symm i)).property, Subgroup.smul_def _ _⟩,
    fun γ hγ ↦ ⟨e ⟨g ⟨γ, hγ⟩, Set.mem_range_self _⟩, ?_⟩,
    fun i j hij ↦ e.symm.injective (Subtype.ext ?_)⟩
  · rw [← Subgroup.mk_smul γ hγ t, ← hg, Equiv.symm_apply_apply, hr]
  · rw [← hr, ← hr]
    exact (hg _ _).2 hij
