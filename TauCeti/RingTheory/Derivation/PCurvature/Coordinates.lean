/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent.Monomial
public import TauCeti.RingTheory.Derivation.PCurvature.Flat

/-!
# Nilpotence of the `p`-curvature in coordinates

Let `∇` be a flat connection on an `A`-module `M`, and let `Ω[A⁄R]` have a finite basis of exact
differentials `ds_i`, with dual derivations `∂_i`. The `p`-curvature `ψ` is nilpotent of exponent
`≤ n` when all products of `n` of its values vanish. The submodule of vectors killed by all these
products is `Module.End.wordKer (c.pCurvature p) n`.

* `TauCeti.ModuleConnection.IsFlat.wordKer_pCurvature_eq`: it suffices to consider the values
  `ψ(∂_i)`.
* `TauCeti.ModuleConnection.IsFlat.wordKer_pCurvature_eq_top_iff`: `ψ` is nilpotent of exponent
  `≤ n` exactly when `∏ i, (∇_{∂_i})^(p * w i) = 0` for all `w` with `∑ i, w i = n`.
* `TauCeti.ModuleConnection.IsFlat.exists_wordKer_pCurvature_eq_top_iff`: if `M` is finitely
  generated, `ψ` is nilpotent exactly when `∇` is quasi-nilpotent, that is, when every vector is
  killed by all sufficiently long words in the `∇_{∂_i}`.

For `d + dx` on `𝔽_p[x]`, where `ψ(∂_x) = 1`, both conditions fail.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Corollary 5.5, (5.5.1)–(5.5.2).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
* The Stacks project, Tags 07JE and 07JG (topologically quasi-nilpotent connections).
-/

public section

open Module.End

namespace TauCeti.ModuleConnection

variable {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] [Finite ι]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A}
  (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
include hs

/-- For a flat connection, a vector is killed by all products of `n` values of the `p`-curvature
exactly when it is killed by all products of `n` of its values `ψ(∂_i)` along the coordinate
derivations. -/
theorem IsFlat.wordKer_pCurvature_eq (hc : c.IsFlat) (p : ℕ) [ExpChar A p] (n : ℕ) :
    wordKer (c.pCurvature p) n = wordKer (fun i ↦ c.pCurvature p (b.dualDerivation i)) n := by
  cases nonempty_fintype ι
  refine le_antisymm (wordKer_le_wordKer_of_mem_span
    (fun i ↦ Submodule.subset_span ⟨b.dualDerivation i, rfl⟩) n)
    (wordKer_le_wordKer_of_mem_span (fun D ↦ ?_) n)
  rw [hc.pCurvature_eq_sum_smul hs p D]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For a flat connection, a vector is killed by all products of `n` values of the `p`-curvature
exactly when it is killed by all products of `n` of the operators `(∇_{∂_i})^p`. -/
theorem IsFlat.mem_wordKer_pCurvature_iff (hc : c.IsFlat) (p : ℕ) [Fact p.Prime] [CharP A p]
    {n : ℕ} {m : M} : m ∈ wordKer (c.pCurvature p) n ↔
      m ∈ wordKer (fun i ↦ c.evalDerivation (b.dualDerivation i) ^ p) n := by
  rw [hc.wordKer_pCurvature_eq hs]
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    simp only [mem_wordKer_succ, ih, ← pCurvature_dualDerivation_restrictScalars c hs p,
      LinearMap.restrictScalars_apply]

omit [Finite ι] in
/-- The covariant derivatives of a flat connection along the coordinate derivations commute. -/
theorem IsFlat.pairwise_commute_evalDerivation_dualDerivation (hc : c.IsFlat) :
    Pairwise fun i j ↦ Commute (c.evalDerivation (b.dualDerivation i))
      (c.evalDerivation (b.dualDerivation j)) :=
  fun i j _ ↦ hc.commute_evalDerivation_of_lie_eq_zero
    (Module.Basis.lie_dualDerivation_eq_zero hs i j)

omit [Finite ι] in
/-- **Nilpotence in coordinates** (Katz, Corollary 5.5, (5.5.1) ⇔ (5.5.2)): all products of `n`
values of the `p`-curvature of a flat connection vanish exactly when
`∏ i, (∇_{∂_i})^(p * w i) = 0` for all exponents `w` with `∑ i, w i = n`. -/
theorem IsFlat.wordKer_pCurvature_eq_top_iff [Fintype ι] (hc : c.IsFlat) (p : ℕ) [Fact p.Prime]
    [CharP A p] {n : ℕ} : wordKer (c.pCurvature p) n = ⊤ ↔ ∀ w : ι → ℕ, ∑ i, w i = n →
      Finset.univ.noncommProd (fun i ↦ c.evalDerivation (b.dualDerivation i) ^ (p * w i))
        (fun _ _ _ _ hij ↦
          (hc.pairwise_commute_evalDerivation_dualDerivation hs hij).pow_pow _ _) = 0 := by
  have hp : Pairwise fun i j ↦ Commute (c.evalDerivation (b.dualDerivation i) ^ p)
      (c.evalDerivation (b.dualDerivation j) ^ p) := fun _ _ hij ↦
    (hc.pairwise_commute_evalDerivation_dualDerivation hs hij).pow_pow _ _
  simp only [Submodule.eq_top_iff', hc.mem_wordKer_pCurvature_iff hs p,
    mem_wordKer_iff_noncommProd hp, ← pow_mul, LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun h w hw m ↦ h m w hw, fun h m w hw ↦ h w hw m⟩

/-- **Nilpotence of the `p`-curvature and quasi-nilpotence.** On a finitely generated module, the
`p`-curvature of a flat connection is nilpotent exactly when every vector is killed by all
sufficiently long words in the covariant derivatives `∇_{∂_i}`. -/
theorem IsFlat.exists_wordKer_pCurvature_eq_top_iff [Module.Finite A M] (hc : c.IsFlat) (p : ℕ)
    [Fact p.Prime] [CharP A p] : (∃ n, wordKer (c.pCurvature p) n = ⊤) ↔
      ⨆ d, wordKer (fun i ↦ c.evalDerivation (b.dualDerivation i)) d = ⊤ := by
  cases nonempty_fintype ι
  rw [← iSup_wordKer_pow_eq_top_iff (hc.pairwise_commute_evalDerivation_dualDerivation hs)
    (Fact.out : p.Prime).ne_zero, iSup_wordKer_eq_top_iff]
  simp only [← hc.mem_wordKer_pCurvature_iff hs p]
  refine ⟨fun ⟨n, hn⟩ m ↦ ⟨n, hn ▸ Submodule.mem_top⟩, fun h ↦ ?_⟩
  choose d hd using h
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine ⟨t.sup d, top_le_iff.1 (ht ▸ Submodule.span_le.2 fun m hm ↦ ?_)⟩
  exact monotone_wordKer _ (Finset.le_sup hm) (hd m)

end TauCeti.ModuleConnection
