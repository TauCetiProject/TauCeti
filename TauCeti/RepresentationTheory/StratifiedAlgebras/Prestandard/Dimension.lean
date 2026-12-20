/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Order.Antisymmetrization
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains

/-!
# Projective dimensions from lengths of chains

For a prestandard stratification, an upper bound on the number of strict steps
starting at a label bounds the projective dimension of its standard. A uniform
bound works for all standard-filtered objects. In particular, if there are `s`
strata then every standard-filtered object has projective dimension strictly
less than `s`, regardless of the number of labels in each stratum.

## References

* O. Mendoza, C. Sáenz and C. Xi, [Homological systems in module categories over
  pre-ordered sets](https://doi.org/10.1093/qmath/han003), Lemma 5.1(b), p. 96.
  Here the relative projectives are projective modules. The proof detects strict
  chains using Ext instead of constructing relative resolutions.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras.IsPrestandardlyStratified

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}
  {i : I} {s : Set I} {M : ModuleCat.{v} R}

/-- Bound a standard by the lengths of the strict chains starting at its label.
A chain with `n` steps has `n + 1` labels. -/
theorem hasProjectiveDimensionLT_standardQuotient (h : IsPrestandardlyStratified D)
    {d : ℕ} (hb : ∀ {n : ℕ} (c : Fin (n + 1) → I), StrictMono c → c 0 = i → n < d) :
    HasProjectiveDimensionLT (standardQuotient D.P i) d := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [hasProjectiveDimensionLT_iff]
  intro n hn N x
  by_contra hx
  obtain ⟨c, hc, h₀, -⟩ := h.exists_strictMono_of_ext_ne_zero hx
  exact (hb c hc h₀).not_ge hn

/-- A common chain bound at the allowed labels bounds every object filtered by
the corresponding standards. -/
theorem hasProjectiveDimensionLT_of_hasFiniteFlag_standardObjects (h : IsPrestandardlyStratified D)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    {d : ℕ} (hb : ∀ {n : ℕ} (c : Fin (n + 1) → I), StrictMono c → c 0 ∈ s → n < d) :
    HasProjectiveDimensionLT M d := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [hasProjectiveDimensionLT_iff]
  intro n hn N x
  by_contra hx
  obtain ⟨j, hj, y, hy⟩ := exists_standardQuotient_ext_ne_zero hM hx
  have := h.hasProjectiveDimensionLT_standardQuotient (i := j) (d := d)
    (fun c hc h₀ ↦ hb c hc (h₀.symm ▸ hj))
  exact hy (y.eq_zero_of_hasProjectiveDimensionLT d hn)

/-- The number of strata, rather than the number of individual labels, is a strict
upper bound on the projective dimension of every standard-filtered object. -/
theorem hasProjectiveDimensionLT_natCard_antisymmetrization (h : IsPrestandardlyStratified D)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M) :
    HasProjectiveDimensionLT M (Nat.card (Antisymmetrization I (· ≤ ·))) := by
  have := D.finite
  have : Finite (Antisymmetrization I (· ≤ ·)) :=
    Finite.of_surjective (toAntisymmetrization (α := I) (· ≤ ·))
      (fun x ↦ ⟨_, toAntisymmetrization_ofAntisymmetrization _ x⟩)
  apply h.hasProjectiveDimensionLT_of_hasFiniteFlag_standardObjects hM
  intro n c hc _
  have hs : StrictMono (toAntisymmetrization (α := I) (· ≤ ·) ∘ c) :=
    fun _ _ hab ↦ toAntisymmetrization_lt_toAntisymmetrization_iff.mpr (hc hab)
  simpa only [Nat.card_fin, Nat.succ_le_iff] using Nat.card_le_card_of_injective _ hs.injective

end TauCeti.StratifiedAlgebras.IsPrestandardlyStratified
