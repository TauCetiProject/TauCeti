/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants

/-!
# Generalized invariants of a group representation

A vector is a generalized invariant if some length suffices for **all** products of
differences of that length to kill it. This makes sense even for noncommuting operators
on an infinite-dimensional module. The increasing filtration starts at zero and its first
step is the ordinary invariant submodule.

For a normal subgroup H, one can first take H-invariants and then generalized invariants
under the quotient. The result in the original space is the intersection of the
H-invariants and the generalized invariants under the full group. This distinction matters
when a quotient group must act on the result, as for cyclotomic descent.

## References

* J.-M. Fontaine, *Presque C_p-représentations* (2003), §2.5, pp. 308–309,
  for the recursive filtration in weight zero.
* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II:
  The C_st-conjecture* (2025), Proposition 2.7, footnote 3, for the product condition.
-/

public section

namespace Representation

noncomputable section

variable {k G V W : Type*} [Semiring k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V)

/-- Step n consists of the vectors annihilated by all length-n products of differences. -/
def genInvariantsFiltration : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => ⨅ g : G, (genInvariantsFiltration n).comap (ρ g - 1)

@[simp]
theorem genInvariantsFiltration_zero : ρ.genInvariantsFiltration 0 = ⊥ := by
  rw [genInvariantsFiltration]

/-- Every difference takes the next step back to the preceding step. -/
theorem mem_genInvariantsFiltration_succ_iff {n : ℕ} {v : V} :
    v ∈ ρ.genInvariantsFiltration (n + 1) ↔
      ∀ g, ρ g v - v ∈ ρ.genInvariantsFiltration n := by
  simp [genInvariantsFiltration, Submodule.mem_iInf]

/-- Membership in a step is simultaneous vanishing for all words of the given length,
with the factors multiplied in list order. -/
theorem mem_genInvariantsFiltration_iff {n : ℕ} {v : V} :
    v ∈ ρ.genInvariantsFiltration n ↔
      ∀ l : List G, l.length = n → (l.map fun g ↦ ρ g - 1).prod v = 0 := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [mem_genInvariantsFiltration_succ_iff]
    constructor
    · intro hv l hl
      rcases l.eq_nil_or_concat' with rfl | ⟨l, g, rfl⟩
      · simp at hl
      simpa [List.prod_append, mul_apply_eq_comp] using
        (ih.mp (hv g) l (by simpa using hl))
    · intro hv g
      apply ih.mpr
      intro l hl
      simpa [List.prod_append, mul_apply_eq_comp] using hv (l ++ [g]) (by simp [hl])

/-- The simultaneous kernels increase with the word length. -/
theorem monotone_genInvariantsFiltration : Monotone ρ.genInvariantsFiltration := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact fun v hv ↦ (ρ.mem_genInvariantsFiltration_succ_iff).mpr fun g ↦
      ih (ρ.mem_genInvariantsFiltration_succ_iff.mp hv g)

/-- The union of the simultaneous kernels of products of differences. -/
def genInvariants : Submodule k V := ⨆ n, ρ.genInvariantsFiltration n

/-- Expand the generalized invariants as a supremum of submodules. -/
theorem genInvariants_def : ρ.genInvariants = ⨆ n, ρ.genInvariantsFiltration n :=
  (rfl)

/-- A single bound on the length must work for every word. -/
theorem mem_genInvariants_iff {v : V} :
    v ∈ ρ.genInvariants ↔ ∃ n, v ∈ ρ.genInvariantsFiltration n := by
  rw [genInvariants_def, Submodule.mem_iSup_of_directed _
    ρ.monotone_genInvariantsFiltration.directed_le]

/-- The action preserves each step, even for noncommutative monoids. -/
theorem genInvariantsFiltration_le_comap (n : ℕ) (g : G) :
    ρ.genInvariantsFiltration n ≤ (ρ.genInvariantsFiltration n).comap (ρ g) := by
  cases n with
  | zero => simp
  | succ n =>
    intro v hv
    have h := ρ.mem_genInvariantsFiltration_succ_iff.mp hv g
    simpa using (ρ.genInvariantsFiltration (n + 1)).add_mem
      (ρ.monotone_genInvariantsFiltration n.le_succ h) hv

/-- The generalized invariants are stable under the action. -/
theorem genInvariants_le_comap (g : G) :
    ρ.genInvariants ≤ ρ.genInvariants.comap (ρ g) := by
  intro v hv
  obtain ⟨n, hn⟩ := ρ.mem_genInvariants_iff.mp hv
  exact ρ.mem_genInvariants_iff.mpr ⟨n, ρ.genInvariantsFiltration_le_comap n g hn⟩

namespace IntertwiningMap

variable {ρ} {σ : Representation k G W}

/-- Equivariant maps preserve the simultaneous nilpotence bound. -/
theorem map_mem_genInvariantsFiltration (f : IntertwiningMap ρ σ) {n : ℕ} {v : V}
    (hv : v ∈ ρ.genInvariantsFiltration n) : f v ∈ σ.genInvariantsFiltration n := by
  induction n generalizing v with
  | zero => simp_all
  | succ n ih =>
    refine σ.mem_genInvariantsFiltration_succ_iff.mpr fun g ↦ ?_
    rw [← f.isIntertwining, ← map_sub]
    exact ih (ρ.mem_genInvariantsFiltration_succ_iff.mp hv g)

/-- Equivariant maps send generalized invariants to generalized invariants. -/
theorem map_mem_genInvariants (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.genInvariants) : f v ∈ σ.genInvariants := by
  obtain ⟨n, hn⟩ := ρ.mem_genInvariants_iff.mp hv
  exact σ.mem_genInvariants_iff.mpr ⟨n, f.map_mem_genInvariantsFiltration hn⟩

/-- An equivariant injection also reflects each simultaneous nilpotence bound. -/
theorem apply_mem_genInvariantsFiltration_iff (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) {n : ℕ} {v : V} :
    f v ∈ σ.genInvariantsFiltration n ↔ v ∈ ρ.genInvariantsFiltration n := by
  induction n generalizing v with
  | zero => simp [map_eq_zero_iff f hf]
  | succ n ih =>
    simp only [mem_genInvariantsFiltration_succ_iff, ← f.isIntertwining, ← map_sub, ih]

/-- An equivariant injection preserves and reflects generalized invariants. -/
theorem apply_mem_genInvariants_iff (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) {v : V} :
    f v ∈ σ.genInvariants ↔ v ∈ ρ.genInvariants := by
  simp only [mem_genInvariants_iff, f.apply_mem_genInvariantsFiltration_iff hf]

end IntertwiningMap

/-- A surjection of acting monoids does not change the difference filtration. -/
theorem genInvariantsFiltration_comp_of_surjective {H : Type*} [Monoid H] (f : H →* G)
    (hf : Function.Surjective f) (n : ℕ) :
    genInvariantsFiltration (ρ.comp f) n = ρ.genInvariantsFiltration n := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext v
    simp only [mem_genInvariantsFiltration_succ_iff, ih, MonoidHom.comp_apply]
    rw [hf.forall]

/-- A surjection of acting monoids preserves the generalized invariant submodule. -/
theorem genInvariants_comp_of_surjective {H : Type*} [Monoid H] (f : H →* G)
    (hf : Function.Surjective f) : genInvariants (ρ.comp f) = ρ.genInvariants := by
  simp only [genInvariants_def, ρ.genInvariantsFiltration_comp_of_surjective f hf]

end

section Group

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The first step is the ordinary invariant submodule. -/
@[simp]
theorem genInvariantsFiltration_one : ρ.genInvariantsFiltration 1 = ρ.invariants := by
  ext v
  simp [mem_genInvariantsFiltration_succ_iff, sub_eq_zero]

/-- Ordinary invariants are generalized invariants of order at most one. -/
theorem invariants_le_genInvariants : ρ.invariants ≤ ρ.genInvariants := by
  intro v hv
  exact ρ.mem_genInvariants_iff.mpr ⟨1, by simpa using hv⟩

/-- The generalized invariants coincide with the invariants exactly when every vector
whose differences are invariant is itself invariant. -/
theorem genInvariants_eq_invariants_iff :
    ρ.genInvariants = ρ.invariants ↔
      ∀ v, (∀ g, ρ g v - v ∈ ρ.invariants) → v ∈ ρ.invariants := by
  constructor
  · intro h v hv
    rw [← h, mem_genInvariants_iff]
    exact ⟨1 + 1, ρ.mem_genInvariantsFiltration_succ_iff.mpr (by simpa using hv)⟩
  · intro h
    refine le_antisymm (fun v hv ↦ ?_) ρ.invariants_le_genInvariants
    obtain ⟨n, hn⟩ := ρ.mem_genInvariants_iff.mp hv
    clear hv
    induction n generalizing v with
    | zero => simp_all
    | succ n ih => exact h v fun g ↦ ih _ (ρ.mem_genInvariantsFiltration_succ_iff.mp hn g)

/-- Generalized invariants vanish exactly when ordinary invariants vanish. -/
@[simp]
theorem genInvariants_eq_bot_iff : ρ.genInvariants = ⊥ ↔ ρ.invariants = ⊥ := by
  refine ⟨fun h ↦ bot_unique (h ▸ ρ.invariants_le_genInvariants), fun h ↦ ?_⟩
  refine (ρ.genInvariants_eq_invariants_iff.mpr fun v hv ↦ ?_).trans h
  exact (ρ.mem_invariants v).mpr fun g ↦ sub_eq_zero.mp (by simpa [h] using hv g)

/-- On H-fixed vectors the quotient action gives the same filtration at every step. -/
@[simp]
theorem mem_genInvariantsFiltration_quotientToInvariants_iff (H : Subgroup G) [H.Normal]
    {n : ℕ} {v : invariants (ρ.comp H.subtype)} :
    v ∈ (ρ.quotientToInvariants H).genInvariantsFiltration n ↔
      (v : V) ∈ ρ.genInvariantsFiltration n := by
  rw [← genInvariantsFiltration_comp_of_surjective _ (QuotientGroup.mk' H)
    (QuotientGroup.mk'_surjective H)]
  symm
  exact (ρ.quotientToInvariants_lift H).apply_mem_genInvariantsFiltration_iff
    (Submodule.injective_subtype _) (v := v)

/-- Generalized invariants under the quotient on H-fixed vectors are exactly
the H-fixed generalized invariants under G. -/
@[simp]
theorem mem_genInvariants_quotientToInvariants_iff (H : Subgroup G) [H.Normal]
    {v : invariants (ρ.comp H.subtype)} :
    v ∈ (ρ.quotientToInvariants H).genInvariants ↔ (v : V) ∈ ρ.genInvariants := by
  simp only [mem_genInvariants_iff, mem_genInvariantsFiltration_quotientToInvariants_iff]

end Group

end Representation
