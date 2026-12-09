/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory
public import TauCeti.ModelTheory.Syntax
public import TauCeti.SetTheory.Forcing.PName.Atomic

/-!
# The forcing relation for formulas of set theory

Let `N` be a set of poset names over a preorder `P` of conditions, smaller conditions being
stronger. Every formula of the first-order language of set theory `FirstOrder.Language.set`,
with its free and bound variables assigned names in `N`, is forced or not by each condition.
Logical equality and membership are forced by the atomic relations
`TauCeti.Forcing.PName.ForcesEq` and `TauCeti.Forcing.PName.ForcesMem`; an implication is forced
at `p` when every strengthening of `p` forcing the hypothesis forces the conclusion; and a
universal formula is forced when each instance by a name of `N` is forced. The quantifiers range
over the stated family `N`, not over all names: in a generic extension `N` is the family of
names whose valuations form the extension.

The forcing relation persists under strengthening (`TauCeti.Forcing.PName.Forces.mono`) and is
regular for density (`TauCeti.Forcing.PName.forces_iff_dense`): a formula is forced at `p` as
soon as it is forced densely below `p`. Negation, conjunction, disjunction, biimplication and the
existential quantifier then satisfy the usual forcing clauses. The existential clause asks for
witnesses densely below `p`, not for a single witness at `p`. Every formula is decided densely
(`TauCeti.Forcing.PName.exists_le_forces_or_forces_not`), and the relation is extensional:
substituting names forced equal to the assigned ones does not change what is forced
(`TauCeti.Forcing.PName.forces_congr`).

## Main declarations

* `TauCeti.Forcing.PName.Forces N φ v xs p`: the condition `p` forces the bounded formula `φ`,
  with its free variables assigned names by `v` and its bound variables by `xs`, the quantifiers
  ranging over `N`.
* `TauCeti.Forcing.PName.Forces.mono`, `TauCeti.Forcing.PName.forces_iff_dense`: persistence and
  density regularity.
* `TauCeti.Forcing.PName.forces_not`, `TauCeti.Forcing.PName.forces_inf`,
  `TauCeti.Forcing.PName.forces_sup`, `TauCeti.Forcing.PName.forces_iff`,
  `TauCeti.Forcing.PName.forces_ex`: the clauses for the derived connectives and the existential
  quantifier.
* `TauCeti.Forcing.PName.exists_le_forces_or_forces_not`: the conditions deciding a formula are
  dense.
* `TauCeti.Forcing.PName.Forces.congr`, `TauCeti.Forcing.PName.forces_congr`: substitution of
  names forced equal.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (Definition 3.3 and Lemma 3.5).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the forcing
  relation and its density properties).
-/

public section

universe u w

namespace TauCeti.Forcing.PName

open FirstOrder Language BoundedFormula

variable {P : Type u} [Preorder P] (N : Set (PName.{u, w} P)) {α : Type*} {n : ℕ}

/-- The condition `p` forces the bounded formula `φ` of set theory, with its free variables
assigned names by `v` and its bound variables by `xs`, the quantifiers ranging over the set `N`
of names. Falsity is never forced, equality and membership are forced by the atomic relations
`ForcesEq` and `ForcesMem`, an implication is forced at `p` when every strengthening of `p`
forcing the hypothesis forces the conclusion, and `∀ x, φ(x)` is forced when `φ(τ)` is forced
for every `τ ∈ N`. -/
def Forces : ∀ {n : ℕ}, Language.set.BoundedFormula α n → (α → N) → (Fin n → N) → P → Prop
  | _, falsum, _, _, _ => False
  | _, equal t₁ t₂, v, xs, p =>
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p
  | _, rel .mem ts, v, xs, p =>
      (Sum.elim v xs (ts 0).toVar).val.ForcesMem (Sum.elim v xs (ts 1).toVar).val p
  | _, imp φ ψ, v, xs, p => ∀ q ≤ p, Forces φ v xs q → Forces ψ v xs q
  | _, all φ, v, xs, p => ∀ τ : N, Forces φ v (Fin.snoc xs τ) p

variable {N} {v v' : α → N} {xs xs' : Fin n → N} {p q : P}

@[simp]
theorem forces_falsum : Forces N (falsum : Language.set.BoundedFormula α n) v xs p ↔ False := by
  rw [Forces]

@[simp]
theorem forces_bot : Forces N (⊥ : Language.set.BoundedFormula α n) v xs p ↔ False :=
  forces_falsum

/-- Logical equality is forced by the atomic forcing relation for equality. -/
@[simp]
theorem forces_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (equal t₁ t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p := by
  rw [Forces]

@[simp]
theorem forces_bdEqual (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (t₁.bdEqual t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p :=
  forces_equal t₁ t₂

/-- The membership symbol is forced by the atomic forcing relation for membership. -/
@[simp]
theorem forces_rel (R : Language.set.Relations 2) (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) :
    Forces N (rel R ts) v xs p ↔
      (Sum.elim v xs (ts 0).toVar).val.ForcesMem (Sum.elim v xs (ts 1).toVar).val p := by
  cases R
  rw [Forces]

@[simp]
theorem forces_mem_boundedFormula₂ (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (mem.boundedFormula₂ t₁ t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesMem (Sum.elim v xs t₂.toVar).val p :=
  forces_rel _ _

/-- An implication is forced at `p` when every strengthening of `p` forcing the hypothesis forces
the conclusion. -/
@[simp]
theorem forces_imp (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ.imp ψ) v xs p ↔ ∀ q ≤ p, Forces N φ v xs q → Forces N ψ v xs q := by
  rw [Forces]

/-- A universal formula is forced when each of its instances by a name of `N` is forced. -/
@[simp]
theorem forces_all (φ : Language.set.BoundedFormula α (n + 1)) :
    Forces N φ.all v xs p ↔ ∀ τ : N, Forces N φ v (Fin.snoc xs τ) p := by
  rw [Forces]

/-! ### Persistence and density -/

/-- **Persistence.** A formula forced at a condition is forced at every strengthening. -/
theorem Forces.mono {φ : Language.set.BoundedFormula α n} (h : Forces N φ v xs p) (hqp : q ≤ p) :
    Forces N φ v xs q := by
  induction φ generalizing p q with
  | falsum => exact ((forces_falsum).mp h).elim
  | equal => exact (forces_equal _ _).mpr (((forces_equal _ _).mp h).mono hqp)
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    exact (forces_rel _ _).mpr (((forces_rel _ _).mp h).mono hqp)
  | imp _ _ =>
    exact (forces_imp _ _).mpr fun r hr ↦ (forces_imp _ _).mp h r (hr.trans hqp)
  | all _ ih => exact (forces_all _).mpr fun τ ↦ ih ((forces_all _).mp h τ) hqp

/-- A formula forced densely below a condition is forced at that condition. -/
theorem forces_of_dense {φ : Language.set.BoundedFormula α n}
    (h : ∀ r ≤ p, ∃ q ≤ r, Forces N φ v xs q) : Forces N φ v xs p := by
  induction φ generalizing p with
  | falsum => obtain ⟨q, -, hq⟩ := h p le_rfl; exact hq
  | equal =>
    exact (forces_equal _ _).mpr <| forcesEq_iff_dense.mpr fun r hr ↦
      let ⟨q, hqr, hq⟩ := h r hr
      ⟨q, hqr, (forces_equal _ _).mp hq⟩
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    exact (forces_rel _ _).mpr <| forcesMem_iff_dense.mpr fun r hr ↦
      let ⟨q, hqr, hq⟩ := h r hr
      ⟨q, hqr, (forces_rel _ _).mp hq⟩
  | imp _ _ _ ih₂ =>
    -- Below a strengthening `s` forcing the hypothesis, the conclusion is forced densely.
    refine (forces_imp _ _).mpr fun s hs hφ ↦ ih₂ fun r hr ↦ ?_
    obtain ⟨q, hqr, hq⟩ := h r (hr.trans hs)
    exact ⟨q, hqr, (forces_imp _ _).mp hq q le_rfl (hφ.mono (hqr.trans hr))⟩
  | all _ ih =>
    refine (forces_all _).mpr fun τ ↦ ih fun r hr ↦ ?_
    obtain ⟨q, hqr, hq⟩ := h r hr
    exact ⟨q, hqr, (forces_all _).mp hq τ⟩

/-- **Density regularity.** A formula is forced at `p` exactly when the conditions forcing it are
dense below `p`. -/
theorem forces_iff_dense {φ : Language.set.BoundedFormula α n} :
    Forces N φ v xs p ↔ ∀ r ≤ p, ∃ q ≤ r, Forces N φ v xs q :=
  ⟨fun h r hr ↦ ⟨r, le_rfl, h.mono hr⟩, forces_of_dense⟩

/-! ### Negation and the derived connectives -/

/-- A negation is forced at `p` when no strengthening of `p` forces the formula. -/
@[simp]
theorem forces_not (φ : Language.set.BoundedFormula α n) :
    Forces N φ.not v xs p ↔ ∀ q ≤ p, ¬Forces N φ v xs q := by
  simp [BoundedFormula.not]

@[simp]
theorem forces_top : Forces N (⊤ : Language.set.BoundedFormula α n) v xs p := by
  simp [top_def]

/-- No condition forces both a formula and its negation. -/
theorem Forces.not_forces_not {φ : Language.set.BoundedFormula α n} (h : Forces N φ v xs p) :
    ¬Forces N φ.not v xs p :=
  fun hn ↦ (forces_not φ).mp hn p le_rfl h

/-- **Density of deciding conditions.** Below every condition some condition forces either the
formula or its negation. -/
theorem exists_le_forces_or_forces_not (φ : Language.set.BoundedFormula α n) (v : α → N)
    (xs : Fin n → N) (p : P) : ∃ q ≤ p, Forces N φ v xs q ∨ Forces N φ.not v xs q := by
  by_cases h : ∃ q ≤ p, Forces N φ v xs q
  · obtain ⟨q, hqp, hq⟩ := h
    exact ⟨q, hqp, .inl hq⟩
  · push Not at h
    exact ⟨p, le_rfl, .inr ((forces_not φ).mpr h)⟩

/-- A double negation is forced exactly where the formula is forced. -/
theorem forces_not_not (φ : Language.set.BoundedFormula α n) :
    Forces N φ.not.not v xs p ↔ Forces N φ v xs p := by
  rw [forces_not, forces_iff_dense]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [forces_not, not_forall, not_not, exists_prop]

/-- A conjunction is forced exactly when both conjuncts are forced. -/
@[simp]
theorem forces_inf (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ ⊓ ψ) v xs p ↔ Forces N φ v xs p ∧ Forces N ψ v xs p := by
  rw [inf_def, forces_not]
  simp only [forces_imp, forces_not, not_forall, not_not, exists_prop]
  refine ⟨fun h ↦ ⟨forces_of_dense fun r hr ↦ ?_, forces_of_dense fun r hr ↦ ?_⟩, ?_⟩
  · obtain ⟨q, hqr, hq, -⟩ := h r hr
    exact ⟨q, hqr, hq⟩
  · obtain ⟨q, hqr, -, s, hsq, hs⟩ := h r hr
    exact ⟨s, hsq.trans hqr, hs⟩
  · rintro ⟨hφ, hψ⟩ r hr
    exact ⟨r, le_rfl, hφ.mono hr, r, le_rfl, hψ.mono hr⟩

/-- A disjunction is forced at `p` when the conditions forcing one of the disjuncts are dense
below `p`. -/
theorem forces_sup (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ ⊔ ψ) v xs p ↔ ∀ r ≤ p, ∃ q ≤ r, Forces N φ v xs q ∨ Forces N ψ v xs q := by
  rw [sup_def, forces_imp]
  simp only [forces_not]
  refine ⟨fun h r hr ↦ ?_, fun h r hr hφ ↦ forces_of_dense fun s hs ↦ ?_⟩
  · by_cases hφ : ∃ q ≤ r, Forces N φ v xs q
    · obtain ⟨q, hqr, hq⟩ := hφ
      exact ⟨q, hqr, .inl hq⟩
    · push Not at hφ
      exact ⟨r, le_rfl, .inr (h r hr hφ)⟩
  · obtain ⟨q, hqs, hq | hq⟩ := h s (hs.trans hr)
    · exact (hφ q (hqs.trans hs) hq).elim
    · exact ⟨q, hqs, hq⟩

/-- A biimplication is forced at `p` when every strengthening of `p` forces both formulas or
neither. -/
@[simp]
theorem forces_iff (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ.iff ψ) v xs p ↔ ∀ q ≤ p, (Forces N φ v xs q ↔ Forces N ψ v xs q) := by
  simp only [BoundedFormula.iff, forces_inf, forces_imp]
  exact ⟨fun h q hq ↦ ⟨h.1 q hq, h.2 q hq⟩, fun h ↦ ⟨fun q hq ↦ (h q hq).1, fun q hq ↦ (h q hq).2⟩⟩

/-- **The existential clause.** An existential formula is forced at `p` when the conditions
forcing some instance by a name of `N` are dense below `p`. A single witness need not exist at
`p` itself. -/
theorem forces_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    Forces N φ.ex v xs p ↔ ∀ r ≤ p, ∃ q ≤ r, ∃ τ : N, Forces N φ v (Fin.snoc xs τ) q := by
  rw [BoundedFormula.ex, forces_not]
  simp only [forces_all, forces_not, not_forall, not_not, exists_prop]
  exact forall₂_congr fun r _ ↦
    ⟨fun ⟨τ, q, hqr, hq⟩ ↦ ⟨q, hqr, τ, hq⟩, fun ⟨q, hqr, τ, hq⟩ ↦ ⟨τ, q, hqr, hq⟩⟩

/-- A condition forcing an instance of a formula forces its existential quantification. -/
theorem Forces.ex {φ : Language.set.BoundedFormula α (n + 1)} {τ : N}
    (h : Forces N φ v (Fin.snoc xs τ) p) : Forces N φ.ex v xs p :=
  (forces_ex φ).mpr fun r hr ↦ ⟨r, le_rfl, τ, h.mono hr⟩

/-! ### Substitution of names forced equal -/

/-- Names forced equal componentwise by two pairs of assignments, as one assignment of all
variables. -/
private theorem forcesEq_sumElim (hv : ∀ a, (v a).val.ForcesEq (v' a).val p)
    (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p) (x : α ⊕ Fin n) :
    (Sum.elim v xs x).val.ForcesEq (Sum.elim v' xs' x).val p := by
  cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, hv, hxs]

/-- **Equality substitution.** If `p` forces the names assigned to each variable by two
assignments to be equal, then `p` forces a formula under the second assignment whenever it forces
it under the first. -/
theorem Forces.congr {φ : Language.set.BoundedFormula α n} (h : Forces N φ v xs p)
    (hv : ∀ a, (v a).val.ForcesEq (v' a).val p) (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p) :
    Forces N φ v' xs' p := by
  induction φ generalizing v v' p with
  | falsum => exact ((forces_falsum).mp h).elim
  | equal t₁ t₂ =>
    have hx := forcesEq_sumElim hv hxs
    rw [forces_equal] at h ⊢
    exact (forcesEq_comm.mp (hx t₁.toVar)).trans (h.trans (hx t₂.toVar))
  | @rel _ l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    have hx := forcesEq_sumElim hv hxs
    rw [forces_rel] at h ⊢
    exact (h.congr_left (hx _)).congr_right (hx _)
  | imp φ ψ ih₁ ih₂ =>
    -- The hypothesis under the second assignment is pulled back to the first by symmetry.
    refine (forces_imp _ _).mpr fun q hqp hφ ↦ ih₂ ((forces_imp _ _).mp h q hqp ?_)
      (fun a ↦ (hv a).mono hqp) fun i ↦ (hxs i).mono hqp
    exact ih₁ hφ (fun a ↦ forcesEq_comm.mp ((hv a).mono hqp))
      fun i ↦ forcesEq_comm.mp ((hxs i).mono hqp)
  | all φ ih =>
    refine (forces_all _).mpr fun τ ↦ ih ((forces_all _).mp h τ) hv fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, forcesEq_self]
    | cast i => simp only [Fin.snoc_castSucc, hxs]

/-- If `p` forces the names assigned to each variable by two assignments to be equal, then `p`
forces a formula under the first assignment exactly when it forces it under the second. -/
theorem forces_congr (φ : Language.set.BoundedFormula α n)
    (hv : ∀ a, (v a).val.ForcesEq (v' a).val p) (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p) :
    Forces N φ v xs p ↔ Forces N φ v' xs' p :=
  ⟨fun h ↦ h.congr hv hxs, fun h ↦ h.congr (fun a ↦ forcesEq_comm.mp (hv a))
    fun i ↦ forcesEq_comm.mp (hxs i)⟩

end TauCeti.Forcing.PName
