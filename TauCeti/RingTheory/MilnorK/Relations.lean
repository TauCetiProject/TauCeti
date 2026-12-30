/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import TauCeti.RingTheory.MilnorK.Basic
import TauCeti.RingTheory.MilnorK.Homogeneous

/-!
# Relations between symbols in Milnor K-theory

The group `K_nᴹ(R)` is presented by symbols `{g₀, …, g_{n-1}}`, subject to additivity in every entry
and to the Steinberg relation for two neighbouring entries that add up to one. So an integer
combination `f` of tuples of units whose symbols add up to zero is a combination of finitely many
of these relations, and only finitely many units occur in them
(`TauCeti.MilnorK.exists_finset_lift_eq_zero`).

This is used to construct maps out of `K_nᴹ(R)` that can only be defined approximately. If a
function `φ` on tuples of units satisfies the relations just for tuples with entries in a finite set
that depends on `f`, then `φ` still sends `f` to zero.

## References

* J. Milnor, *Algebraic K-theory and quadratic forms*, Invent. Math. 9 (1970), 318–344, §1, for the
  presentation.
-/

public section

universe w

namespace TauCeti.MilnorK

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The defining relations between the symbols of length `n`: additivity in every entry, and the
Steinberg relation for two neighbouring entries. -/
private inductive IsSymbolRelation : FreeAddCommGroup (Fin n → Rˣ) → Prop
  | add (g : Fin n → Rˣ) (i : Fin n) (a b : Rˣ) :
      IsSymbolRelation (.of (Function.update g i (a * b)) -
        (.of (Function.update g i a) + .of (Function.update g i b)))
  | steinberg (g : Fin n → Rˣ) (i : ℕ) (hi : i + 1 < n)
      (h : (g ⟨i, Nat.lt_of_succ_lt hi⟩ : R) + g ⟨i + 1, hi⟩ = 1) : IsSymbolRelation (.of g)

/-- A combination of tuples whose symbols add up to zero is a combination of the defining
relations. -/
private theorem mem_closure_isSymbolRelation {f : FreeAddCommGroup (Fin n → Rˣ)}
    (hf : FreeAddCommGroup.lift (fun g ↦ symbol (List.ofFn g)) f = 0) :
    f ∈ AddSubgroup.closure {r | IsSymbolRelation (R := R) (n := n) r} := by
  set S := AddSubgroup.closure {r | IsSymbolRelation (R := R) (n := n) r}
  have hrel {r : FreeAddCommGroup (Fin n → Rˣ)} (hr : IsSymbolRelation r) :
      QuotientAddGroup.mk' S r = 0 :=
    (QuotientAddGroup.eq_zero_iff r).2 (AddSubgroup.subset_closure hr)
  -- The class of a tuple modulo the relations depends only on its symbol.
  let φ : degree R n →ₗ[ℤ] FreeAddCommGroup (Fin n → Rˣ) ⧸ S :=
    degreeLift (fun g ↦ QuotientAddGroup.mk' S (.of g))
      (fun g i a b ↦ by
        rw [← map_add, ← sub_eq_zero, ← map_sub]
        exact hrel (.add g i a b))
      fun g i hi h ↦ hrel (.steinberg g i hi h)
  let ev : FreeAddCommGroup (Fin n → Rˣ) →+ degree R n :=
    FreeAddCommGroup.lift fun g ↦ ⟨symbol (List.ofFn g), symbol_ofFn_mem_degree g⟩
  have hev : (degree R n).subtype.toAddMonoidHom.comp ev =
      FreeAddCommGroup.lift fun g ↦ symbol (List.ofFn g) := by
    ext g
    simp [ev]
  have hφ : φ.toAddMonoidHom.comp ev = QuotientAddGroup.mk' S := by
    ext g
    simp [ev, φ]
  have h0 : ev f = 0 := Subtype.ext ((DFunLike.congr_fun hev f).trans hf)
  rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, ← hφ]
  simp [h0]

/-- **A relation between symbols involves only finitely many units.** Let `f` be an integer
combination of `n`-tuples of units of `R` whose symbols add up to zero in `K_nᴹ(R)`. There is a
finite set `T` of units such that every function `φ` on `n`-tuples of units, with values in an
abelian group, that is additive in each entry and satisfies the Steinberg relation as long as only
units of `T` are involved sends `f` to zero. -/
theorem exists_finset_lift_eq_zero {f : FreeAddCommGroup (Fin n → Rˣ)}
    (hf : FreeAddCommGroup.lift (fun g ↦ symbol (List.ofFn g)) f = 0) :
    ∃ T : Finset Rˣ, ∀ {A : Type w} [AddCommGroup A] (φ : (Fin n → Rˣ) → A),
      (∀ (g : Fin n → Rˣ) (i : Fin n) (a b : Rˣ), (∀ j, g j ∈ T) → a ∈ T → b ∈ T → a * b ∈ T →
        φ (Function.update g i (a * b)) = φ (Function.update g i a) + φ (Function.update g i b)) →
      (∀ (g : Fin n → Rˣ) (i : ℕ) (hi : i + 1 < n), (∀ j, g j ∈ T) →
        (g ⟨i, Nat.lt_of_succ_lt hi⟩ : R) + g ⟨i + 1, hi⟩ = 1 → φ g = 0) →
      FreeAddCommGroup.lift φ f = 0 := by
  classical
  replace hf := mem_closure_isSymbolRelation hf
  induction hf using AddSubgroup.closure_induction with
  | mem r hr =>
    cases hr with
    | add g i a b =>
      refine ⟨Finset.univ.image g ∪ {a, b, a * b}, fun {A} _ φ hmul _ ↦ ?_⟩
      simp [hmul g i a b (by simp) (by simp) (by simp) (by simp)]
    | steinberg g i hi h =>
      refine ⟨Finset.univ.image g, fun {A} _ φ _ hst ↦ ?_⟩
      simpa using hst g i hi (by simp) h
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun {A} _ φ hmul hst ↦ ?_⟩
    rw [map_add, hS φ (fun g i a b hg ha hb hab ↦ hmul g i a b (by grind) (by grind) (by grind)
      (by grind)) fun g i hi hg ↦ hst g i hi (by grind), hT φ (fun g i a b hg ha hb hab ↦
        hmul g i a b (by grind) (by grind) (by grind) (by grind))
      fun g i hi hg ↦ hst g i hi (by grind), add_zero]
  | neg x _ hx =>
    obtain ⟨T, hT⟩ := hx
    exact ⟨T, fun {A} _ φ hmul hst ↦ by rw [map_neg, hT φ hmul hst, neg_zero]⟩

end TauCeti.MilnorK
