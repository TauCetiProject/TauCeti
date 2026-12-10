/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.PName.Completion
public import TauCeti.SetTheory.Forcing.PName.Map
public import TauCeti.SetTheory.Forcing.RegularCompletion.Equivalence

/-!
# Forcing along dense maps of conditions

Let `f : P →o Q` be a *dense map* of preorders of forcing conditions: a monotone map that reflects
compatibility (if `f p` and `f p'` have a common strengthening, so do `p` and `p'`) and whose range
is dense (every condition of `Q` lies above some `f p`). It acts on poset names by mapping their
conditions (`TauCeti.Forcing.PName.map`). This file proves that forcing is invariant under this
action: a condition `p` forces a formula of set theory, with its quantifiers ranging over a family
`N` of `P`-names, exactly when `f p` forces it with the quantifiers ranging over the mapped family
and the variables assigned the mapped names. Every order isomorphism is a dense map, so in
particular forcing is equivariant under automorphisms of the forcing notion, which is the symmetry
used by weak homogeneity (`TauCeti.Forcing.IsWeaklyHomogeneous`).

## Implementation notes

For the atomic formulas, a dense map followed by a completion map of `Q` is a completion map of
`P` (`TauCeti.Forcing.CompletionMap.comp`), and mapping conditions and then relabelling is
relabelling along the composite (`TauCeti.Forcing.PName.relabel_map`), so atomic forcing at `f p`
and at `p` both describe the same Boolean value in the regular completion of `Q`. The induction on
formulas then uses that every strengthening of `f p` lies above `f r` for some strengthening `r`
of `p`, together with density regularity of forcing.

The quantifier domains are related as in `TauCeti.Forcing.BName.truth_map`: a surjection `g` from
`N` onto the family `M` of `Q`-names sends each name to its image, which covers both the image of
`N` and, for an automorphism, a family `N` closed under it.

## Main declarations

* `TauCeti.Forcing.PName.forcesEq_map_iff`, `TauCeti.Forcing.PName.forcesMem_map_iff`: atomic
  forcing along a dense map.
* `TauCeti.Forcing.PName.forces_map_iff`: forcing of formulas along a dense map.
* `TauCeti.Forcing.PName.forces_map_orderIso_iff`: equivariance of forcing under order
  isomorphisms.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §7 (dense embeddings, and forcing transferred along them).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms
  of forcing notions acting on names).
-/

public section

universe u u' w

namespace TauCeti.Forcing.PName

open FirstOrder Language BoundedFormula

variable {P : Type u} {Q : Type u'} [Preorder P] [Preorder Q] {σ τ : PName.{u, w} P} {p : P}
  {α : Type*} {n : ℕ}

section DenseMap

variable (f : P →o Q) (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
  (hd : ∀ q, ∃ p, f p ≤ q)

include hf hd

/-- Atomic forcing of equality along a dense map: `f p` forces the mapped names equal exactly when
`p` forces the names equal. -/
theorem forcesEq_map_iff : (σ.map f).ForcesEq (τ.map f) (f p) ↔ σ.ForcesEq τ p := by
  -- Both sides compare with the same Boolean value in the regular completion of `Q`.
  rw [regularCompletionMap.forcesEq_iff_le_eqVal_relabel,
    (regularCompletionMap.comp f hf hd).forcesEq_iff_le_eqVal_relabel, relabel_map, relabel_map,
    CompletionMap.coe_comp, Function.comp_apply]

/-- Atomic forcing of membership along a dense map: `f p` forces membership between the mapped
names exactly when `p` forces membership between the names. -/
theorem forcesMem_map_iff : (σ.map f).ForcesMem (τ.map f) (f p) ↔ σ.ForcesMem τ p := by
  rw [regularCompletionMap.forcesMem_iff_le_memVal_relabel,
    (regularCompletionMap.comp f hf hd).forcesMem_iff_le_memVal_relabel, relabel_map, relabel_map,
    CompletionMap.coe_comp, Function.comp_apply]

/-- **Forcing along a dense map.** Let `g` map a family `N` of `P`-names onto a family `M` of
`Q`-names, sending each name to its image under `f`. Then `f p` forces a formula of set theory,
with its quantifiers ranging over `M` and its variables assigned the images of the names assigned
by `v` and `xs`, exactly when `p` forces it with the quantifiers ranging over `N`. -/
theorem forces_map_iff {N : Set (PName.{u, w} P)} {M : Set (PName.{u', w} Q)} {g : N → M}
    (hg : Function.Surjective g) (hgf : ∀ τ, (g τ).val = τ.val.map f)
    (φ : Language.set.BoundedFormula α n) (v : α → N) (xs : Fin n → N) :
    Forces M φ (g ∘ v) (g ∘ xs) (f p) ↔ Forces N φ v xs p := by
  have h {m : ℕ} (ys : Fin m → N) (x : α ⊕ Fin m) :
      (Sum.elim (g ∘ v) (g ∘ ys) x).val = (Sum.elim v ys x).val.map f := by
    cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hgf]
  induction φ generalizing p with
  | falsum => simp only [not_forces_falsum]
  | equal => rw [forces_equal, forces_equal, h, h, forcesEq_map_iff f hf hd]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [forces_rel, forces_rel, h, h, forcesMem_map_iff f hf hd]
  | imp _ _ ihφ ihψ =>
    rw [forces_imp, forces_imp]
    refine ⟨fun H r hr hφ ↦ (ihψ ..).1 (H _ (f.mono hr) ((ihφ ..).2 hφ)), fun H q hq hφ ↦ ?_⟩
    -- Below `q ≤ f p`, the images of strengthenings of `p` are dense, and they force the
    -- conclusion.
    refine forces_iff_dense.2 fun s hs ↦ ?_
    obtain ⟨r', hr'⟩ := hd s
    obtain ⟨r, hrr', hrp⟩ := hf r' p ⟨f r', le_rfl, hr'.trans (hs.trans hq)⟩
    have hrs : f r ≤ s := (f.mono hrr').trans hr'
    exact ⟨f r, hrs, (ihψ ..).2 (H r hrp ((ihφ ..).1 (hφ.mono (hrs.trans hs))))⟩
  | all _ ih =>
    rw [forces_all, forces_all, hg.forall]
    simp only [← ih, Fin.comp_snoc]

end DenseMap

/-- **Equivariance of forcing.** Let `g` map a family `N` of `P`-names onto a family `M` of
`Q`-names, sending each name to its image under the order isomorphism `π`. Then `π p` forces a
formula over `M` with the mapped names assigned to its variables exactly when `p` forces it over
`N`. -/
theorem forces_map_orderIso_iff (π : P ≃o Q) {N : Set (PName.{u, w} P)}
    {M : Set (PName.{u', w} Q)} {g : N → M} (hg : Function.Surjective g)
    (hgπ : ∀ τ, (g τ).val = τ.val.map π) (φ : Language.set.BoundedFormula α n) (v : α → N)
    (xs : Fin n → N) : Forces M φ (g ∘ v) (g ∘ xs) (π p) ↔ Forces N φ v xs p :=
  forces_map_iff (π : P →o Q)
    (fun _ _ ⟨s, hsp, hsp'⟩ ↦ ⟨π.symm s, π.symm_apply_le.2 hsp, π.symm_apply_le.2 hsp'⟩)
    (fun q ↦ ⟨π.symm q, (π.apply_symm_apply q).le⟩) hg hgπ φ v xs

end TauCeti.Forcing.PName
