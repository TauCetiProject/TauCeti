/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.PunctualWeight.Basic
public import TauCeti.RepresentationTheory.Semisimplification

import TauCeti.NumberTheory.WeilNumber.Twist
import TauCeti.RepresentationTheory.Irreducible

/-!
# The weight filtration of a semisimple representation

Let `ρ` be a finite-dimensional representation of a monoid `G` over a field `K` of characteristic
zero, `q` a real number and `Φ x ∈ G` elements of degrees `d x`, such as geometric Frobenius
elements at the closed points of a curve over a finite field with `q` elements. An irreducible
representation with a weight filtration is punctually pure: the eigenvalues of all `ρ (Φ x)` are
Weil numbers of one weight `n`, relative to `q ^ d x`. Hence a semisimple representation has a
weight filtration exactly when each of its irreducible subrepresentations is punctually pure.

The main result detects this at a single place, which may be a missing point of the curve. Suppose
that each irreducible subrepresentation of `ρ` is the twist, by a character `χ` with
`χ (Φ x) = b ^ d x`, of a representation that is punctually pure of weight `0`. For the monodromy
representation of a lisse `ℓ`-adic sheaf on a curve this is a theorem of L. Lafforgue; here it is a
hypothesis. Let `φ ∈ G` be a further element of degree `e`, with `χ φ = b ^ e`, such as the image of
a geometric Frobenius lift in the Weil group of the local field at a missing point, and suppose that
the representations of weight `0` are mixed at `φ`; for sheaves this follows from Deligne's theorem
on the weights of local monodromy, and it is automatic if `φ` is one of the `Φ x` and `e = d x`. If
`ρ φ` is mixed, then `ρ` has a weight filtration
(`Representation.isWeightFiltration_weightFiltration_of_isMixed_apply`). For a representation that
is not semisimple the same hypotheses on its semisimplification still imply that every `ρ (Φ x)` is
mixed, with weights and multiplicities independent of `x`
(`Representation.exists_forall_isMixed_and_weightMultiset_eq_of_isMixed_apply`); the existence of
the filtration is not claimed.

## Main results

* `Representation.IsWeightFiltration.exists_forall_isPure`: an irreducible representation with a
  weight filtration is punctually pure.
* `Representation.isWeightFiltration_weightFiltration_iff_of_isSemisimpleRepresentation`: the
  criterion for semisimple representations.
* `Representation.exists_forall_isPure_of_isMixed_apply`: a twist by a constant character of a
  representation punctually pure of weight `0` is punctually pure if it is mixed at one place.
* `Representation.isWeightFiltration_weightFiltration_of_isMixed_apply`,
  `Representation.exists_forall_isMixed_and_weightMultiset_eq_of_isMixed_apply`: the consequences of
  mixedness at one place.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Proposition 2.7.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Théorème VII.6 and Corollaire VII.8.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.8 and (3.4.1).
-/

public section

open Module TauCeti

namespace Representation

variable {K G V X : Type*} [Field K] [Algebra ℚ K] [Monoid G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {ρ : Representation K G V} {Φ : X → G} {d : X → ℕ+}

/-- **An irreducible representation with a weight filtration is punctually pure**: all `ρ (Φ x)` are
pure of one weight `n`, which does not depend on `x`. -/
theorem IsWeightFiltration.exists_forall_isPure [ρ.IsIrreducible] {Fil : ℤ → Subrepresentation ρ}
    (h : IsWeightFiltration q Φ d Fil) : ∃ n : ℤ, ∀ x, IsPure (q ^ (d x : ℕ)) n (ρ (Φ x)) := by
  obtain ⟨a, ha⟩ := h.exists_eq_bot
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
  -- The filtration jumps from `0` to everything at the least step `c` where it is everything.
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd (P := fun b ↦ Fil b = ⊤)
    ⟨a, fun b hb ↦ le_of_not_gt fun hba ↦
      hne (ha.symm.trans (top_unique (hb.ge.trans (h.monotone hba.le))))⟩ h.exists_eq_top
  have hbot (b : ℤ) (hb : b < c) : (Fil b).toSubmodule = ⊥ := by
    rw [(eq_bot_or_eq_top (Fil b)).resolve_right fun hb' ↦ hb.not_ge (hmin b hb'),
      Subrepresentation.toSubmodule_bot]
  have htop (b : ℤ) (hb : c ≤ b) : (Fil b).toSubmodule = ⊤ := by
    rw [top_unique (hc.ge.trans (h.monotone hb)), Subrepresentation.toSubmodule_top]
  refine ⟨c, fun x ↦ ?_⟩
  simpa only [zero_add] using
    (isGradedPure_iff_isPure_of_eq_bot_of_eq_top hbot htop).1 (h.isGradedPure x)

/-- **The weight filtration of a semisimple representation.** For a nonempty family `Φ`, a
semisimple representation has a weight filtration, namely `Representation.weightFiltration`, exactly
when each of its irreducible subrepresentations is punctually pure of some weight. -/
theorem isWeightFiltration_weightFiltration_iff_of_isSemisimpleRepresentation [Nonempty X]
    [ρ.IsSemisimpleRepresentation] :
    IsWeightFiltration q Φ d (ρ.weightFiltration q Φ d) ↔
      ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible →
        ∃ n : ℤ, ∀ x, IsPure (q ^ (d x : ℕ)) n (τ.toRepresentation (Φ x)) := by
  refine ⟨fun h τ hτ ↦ (h.comap τ.subtype τ.subtype_injective).exists_forall_isPure, fun h ↦ ?_⟩
  -- `P n` is the sum of the irreducible subrepresentations that are punctually pure of weight `n`.
  let P (n : ℤ) : Submodule K V := ⨆ (τ : Subrepresentation ρ)
    (_ : ∀ x, IsPure (q ^ (d x : ℕ)) n (τ.toRepresentation (Φ x))), τ.toSubmodule
  have hPle (x : X) (n : ℤ) : P n ≤ weightPart (q ^ (d x : ℕ)) n (ρ (Φ x)) :=
    iSup₂_le fun τ hτ ↦ le_weightPart_of_isPure (τ.apply_mem_toSubmodule (Φ x)) <| by
      simpa only [Subrepresentation.toRepresentation_apply] using hτ x
  have hPtop : ⨆ n, P n = ⊤ := by
    rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
    refine iSup_le fun ⟨τ, hτ⟩ ↦ ?_
    obtain ⟨n, hn⟩ := h τ (isIrreducible_toRepresentation_of_isAtom hτ)
    exact le_iSup_of_le n (le_iSup₂_of_le τ hn le_rfl)
  -- As the weight parts of `ρ (Φ x)` are independent and the `P n` span, `P n` is the whole part.
  have hP (x : X) : P = fun n ↦ weightPart (q ^ (d x : ℕ)) n (ρ (Φ x)) :=
    (iSupIndep_weightPart.le_iff_eq_of_iSup_eq_top hPtop).1 (hPle x)
  refine isWeightFiltration_iff.2 fun x ↦ ⟨?_, fun a ↦ ?_⟩
  · rw [isMixed_iff_iSup_weightPart_eq_top, ← hPtop, hP x]
  · refine le_antisymm (toSubmodule_weightFiltration_le x) (iSup₂_le fun k hk ↦ ?_)
    rw [← congrFun (hP x) k]
    exact iSup₂_le fun τ hτ ↦ Subrepresentation.toSubmodule_le_toSubmodule.2 <|
      le_weightFiltration_iff_toSubmodule_le.2 fun y ↦
        ((le_iSup₂_of_le τ hτ le_rfl).trans (hPle y k)).trans (le_iSup₂_of_le k hk le_rfl)

/-- **A constant twist that is mixed at one place is punctually pure.** Let `χ` be a character with
`χ (Φ x) = b ^ d x` for all `x` and `χ φ = b ^ e`, and suppose that `ρ` is the twist by `χ` of a
representation that is pure of weight `0` at every `Φ x` and mixed at `φ`. If `ρ φ` is mixed, then
`ρ` is punctually pure of some weight `n`. -/
theorem exists_forall_isPure_of_isMixed_apply {χ : G →* Kˣ} {b : Kˣ} {φ : G} {e : ℕ+}
    (hχ : ∀ x, χ (Φ x) = b ^ (d x : ℕ)) (hχφ : χ φ = b ^ (e : ℕ))
    (hpure : ∀ x, IsPure (q ^ (d x : ℕ)) 0 (charTwist χ⁻¹ ρ (Φ x)))
    (hmix : IsMixed (q ^ (e : ℕ)) (charTwist χ⁻¹ ρ φ)) (hφ : IsMixed (q ^ (e : ℕ)) (ρ φ)) :
    ∃ n : ℤ, ∀ x, IsPure (q ^ (d x : ℕ)) n (ρ (Φ x)) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨0, fun _ ↦ isPure_of_subsingleton⟩
  have htwist (g : G) : (χ g : K) • charTwist χ⁻¹ ρ g = ρ g := by
    rw [charTwist_apply, smul_smul, inv_apply, Units.mul_inv, one_smul]
  -- Relative powers of `q` may be replaced by powers of `|q|`, as they are greater than `1`.
  have habs {r : ℕ} (hr : 1 < q ^ r) : |q| ^ r = q ^ r := by
    rw [← abs_pow, abs_of_pos (one_pos.trans hr)]
  rw [← htwist φ, hmix.isMixed_smul_iff_exists_isWeilNumber, hχφ, Units.val_pow_eq_pow_val,
    ← habs hmix.one_lt] at hφ
  obtain ⟨n, hn⟩ := hφ
  have hb := (isWeilNumber_pow_iff e.ne_zero (abs_nonneg q)).1 hn
  refine ⟨n, fun x ↦ ?_⟩
  have hbx := (isWeilNumber_pow_iff (d x).ne_zero (abs_nonneg q)).2 hb
  rw [habs (hpure x).isMixed.one_lt] at hbx
  rw [← htwist (Φ x), hχ x, Units.val_pow_eq_pow_val]
  simpa only [add_zero] using (hpure x).smul hbx

/-- **One mixed place gives a weight filtration.** Let `φ ∈ G`, and let `e ≥ 1` be its degree.
Suppose that each irreducible subrepresentation of the semisimple representation `ρ` is the twist by
a character `χ`, with `χ (Φ x) = b ^ d x` for all `x` and `χ φ = b ^ e`, of a representation that is
pure of weight `0` at every `Φ x` and mixed at `φ`. If `ρ φ` is mixed, then `ρ` has a weight
filtration. -/
theorem isWeightFiltration_weightFiltration_of_isMixed_apply [Nonempty X]
    [ρ.IsSemisimpleRepresentation] {φ : G} {e : ℕ+}
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible → ∃ (χ : G →* Kˣ) (b : Kˣ),
      (∀ x, χ (Φ x) = b ^ (d x : ℕ)) ∧ χ φ = b ^ (e : ℕ) ∧
      (∀ x, IsPure (q ^ (d x : ℕ)) 0 (charTwist χ⁻¹ τ.toRepresentation (Φ x))) ∧
      IsMixed (q ^ (e : ℕ)) (charTwist χ⁻¹ τ.toRepresentation φ))
    (hφ : IsMixed (q ^ (e : ℕ)) (ρ φ)) :
    IsWeightFiltration q Φ d (ρ.weightFiltration q Φ d) := by
  refine isWeightFiltration_weightFiltration_iff_of_isSemisimpleRepresentation.2 fun τ hτ ↦ ?_
  obtain ⟨χ, b, hχ, hχφ, hpure, hmix⟩ := h τ hτ
  exact exists_forall_isPure_of_isMixed_apply hχ hχφ hpure hmix <|
    hφ.of_injective τ.toSubmodule.injective_subtype <| by
      simpa only [Subrepresentation.toLinearMap_subtype] using (τ.subtype.isIntertwining' φ).symm

/-- **One mixed place makes every place mixed, with the same weights.** Let `φ ∈ G`, and let `e ≥ 1`
be its degree. Suppose that each irreducible constituent of `ρ`, that is, each irreducible
subrepresentation of its semisimplification, is the twist by a character `χ`, with
`χ (Φ x) = b ^ d x` for all `x` and `χ φ = b ^ e`, of a representation that is pure of weight `0` at
every `Φ x` and mixed at `φ`. If `ρ φ` is mixed, then every `ρ (Φ x)` is mixed, and its weights with
their multiplicities do not depend on `x`. The representation `ρ` need not be semisimple. -/
theorem exists_forall_isMixed_and_weightMultiset_eq_of_isMixed_apply {φ : G} {e : ℕ+}
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ (χ : G →* Kˣ) (b : Kˣ), (∀ x, χ (Φ x) = b ^ (d x : ℕ)) ∧ χ φ = b ^ (e : ℕ) ∧
        (∀ x, IsPure (q ^ (d x : ℕ)) 0 (charTwist χ⁻¹ τ.toRepresentation (Φ x))) ∧
        IsMixed (q ^ (e : ℕ)) (charTwist χ⁻¹ τ.toRepresentation φ))
    (hφ : IsMixed (q ^ (e : ℕ)) (ρ φ)) :
    ∃ w : Multiset ℤ, ∀ x, IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) ∧
      weightMultiset (q ^ (d x : ℕ)) (ρ (Φ x)) = w := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨y⟩⟩
  · exact ⟨0, isEmptyElim⟩
  have hss (g : G) := ρ.charpoly_semisimplification_apply g
  have : Nonempty X := ⟨y⟩
  have hW := isWeightFiltration_weightFiltration_of_isMixed_apply h
    ((isMixed_iff_of_charpoly_eq (hss φ)).2 hφ)
  refine ⟨weightMultiset (q ^ (d y : ℕ)) (ρ (Φ y)), fun x ↦
    ⟨(isMixed_iff_of_charpoly_eq (hss (Φ x))).1 (hW.isMixed x), ?_⟩⟩
  rw [← weightMultiset_eq_of_charpoly_eq (hss (Φ x)),
    ← weightMultiset_eq_of_charpoly_eq (hss (Φ y)), hW.weightMultiset_eq x y]

end Representation
