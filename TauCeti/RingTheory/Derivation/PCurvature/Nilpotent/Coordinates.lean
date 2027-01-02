/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent.Monomial
public import TauCeti.RingTheory.Derivation.PCurvature.Nilpotent

/-!
# Nilpotence of the `p`-curvature in coordinates

Let `∇` be a flat connection on an `A`-module `M`, and let `Ω[A⁄R]` have a finite basis of exact
differentials `ds_i`, with dual derivations `∂_i`. The `p`-curvature `ψ` is nilpotent of exponent
`≤ n` when all products of `n` of its values vanish. The submodule of vectors killed by all these
products is `Module.End.wordKer (c.pCurvature p) n`.

* `TauCeti.ModuleConnection.IsFlat.wordKer_pCurvature_eq`: it suffices to consider the values
  `ψ(∂_i)`.
* `TauCeti.ModuleConnection.IsFlat.isNilpotentPCurvature_iff_multiIndexPow`: `ψ` is nilpotent of
  exponent `≤ n` exactly when `∏ i, (∇_{∂_i})^(p * w i) = 0` for all `w` with `∑ i, w i = n`.
* `TauCeti.ModuleConnection.IsFlat.iSup_wordKer_pCurvature_eq_top_iff`: `ψ` is locally nilpotent
  exactly when `∇` is quasi-nilpotent, that is, when every vector is killed by all sufficiently long
  words in the `∇_{∂_i}`.
* `TauCeti.ModuleConnection.IsFlat.exists_isNilpotentPCurvature_iff`: if `M` is finitely
  generated, `ψ` is nilpotent exactly when every `∇_{∂_i}` is locally nilpotent.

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

/-- For a flat connection, a vector is killed by all products of `n` values of the `p`-curvature
exactly when it is killed by all products of `n` of its values `ψ(∂_i)` along the derivations dual
to a finite basis of `Ω[A⁄R]`. -/
theorem IsFlat.wordKer_pCurvature_eq (hc : c.IsFlat) (b : Module.Basis ι A Ω[A⁄R]) (p : ℕ)
    [ExpChar A p] (n : ℕ) :
    wordKer (c.pCurvature p) n = wordKer (fun i ↦ c.pCurvature p (b.dualDerivation i)) n := by
  cases nonempty_fintype ι
  refine le_antisymm (wordKer_le_wordKer_of_mem_span
    (fun i ↦ Submodule.subset_span ⟨b.dualDerivation i, rfl⟩) n)
    (wordKer_le_wordKer_of_mem_span (fun D ↦ ?_) n)
  rw [hc.pCurvature_eq_sum_liftKaehlerDifferential_smul p b D]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
include hs

/-- For a flat connection, a vector is killed by all products of `n` values of the `p`-curvature
exactly when it is killed by all products of `n` of the operators `(∇_{∂_i})^p`. -/
theorem IsFlat.mem_wordKer_pCurvature_iff (hc : c.IsFlat) (p : ℕ) [Fact p.Prime] [CharP A p]
    {n : ℕ} {m : M} : m ∈ wordKer (c.pCurvature p) n ↔
      m ∈ wordKer (fun i ↦ c.evalDerivation (b.dualDerivation i) ^ p) n := by
  rw [hc.wordKer_pCurvature_eq b]
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    simp only [mem_wordKer_succ, ih, ← pCurvature_dualDerivation_restrictScalars c hs p,
      LinearMap.restrictScalars_apply]

omit [Finite ι] in
/-- **Nilpotence in coordinates** (Katz, Corollary 5.5, (5.5.1) ⇔ (5.5.2)): all products of `n`
values of the `p`-curvature of a flat connection vanish exactly when
`∏ i, (∇_{∂_i})^(p * w i) = 0` for all exponents `w` with `∑ i, w i = n`. -/
theorem IsFlat.isNilpotentPCurvature_iff_multiIndexPow [Fintype ι] (hc : c.IsFlat) (p : ℕ)
    [Fact p.Prime] [CharP A p] {n : ℕ} : c.IsNilpotentPCurvature p n ↔ ∀ w : ι → ℕ, ∑ i, w i = n →
      multiIndexPow (fun i ↦ c.evalDerivation (b.dualDerivation i))
        (hc.commute_evalDerivation_dualDerivation hs) (fun i ↦ p * w i) = 0 := by
  rw [c.isNilpotentPCurvature_def p n]
  have hcomm := hc.commute_evalDerivation_dualDerivation hs
  simp only [Submodule.eq_top_iff', hc.mem_wordKer_pCurvature_iff hs p,
    mem_wordKer_iff_multiIndexPow fun i j ↦ (hcomm i j).pow_pow p p, multiIndexPow_pow _ hcomm,
    LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun h w hw m ↦ h m w hw, fun h m w hw ↦ h w hw m⟩

/-- **Local nilpotence of the `p`-curvature and quasi-nilpotence.** The `p`-curvature of a flat
connection is locally nilpotent exactly when every vector is killed by all sufficiently long words
in the covariant derivatives `∇_{∂_i}`. By
`Module.End.iSup_wordKer_eq_top_iff_forall_exists_pow_apply_eq_zero`, this means that every
`∇_{∂_i}` is locally nilpotent. -/
theorem IsFlat.iSup_wordKer_pCurvature_eq_top_iff (hc : c.IsFlat) (p : ℕ) [Fact p.Prime]
    [CharP A p] : ⨆ n, wordKer (c.pCurvature p) n = ⊤ ↔
      ⨆ d, wordKer (fun i ↦ c.evalDerivation (b.dualDerivation i)) d = ⊤ := by
  rw [← iSup_wordKer_pow_eq_top_iff (hc.commute_evalDerivation_dualDerivation hs)
    (Fact.out : p.Prime).ne_zero, iSup_wordKer_eq_top_iff, iSup_wordKer_eq_top_iff]
  simp only [hc.mem_wordKer_pCurvature_iff hs p]

/-- **Nilpotence of the `p`-curvature and quasi-nilpotence.** On a finitely generated module, the
`p`-curvature of a flat connection is nilpotent exactly when every vector is killed by some power of
each covariant derivative `∇_{∂_i}`. -/
theorem IsFlat.exists_isNilpotentPCurvature_iff [Module.Finite A M] (hc : c.IsFlat) (p : ℕ)
    [Fact p.Prime] [CharP A p] : (∃ n, c.IsNilpotentPCurvature p n) ↔
      ∀ i m, ∃ k, (c.evalDerivation (b.dualDerivation i) ^ k) m = 0 := by
  simp only [c.isNilpotentPCurvature_def p]
  rw [exists_wordKer_eq_top_iff_of_finite, hc.iSup_wordKer_pCurvature_eq_top_iff hs p,
    iSup_wordKer_eq_top_iff_forall_exists_pow_apply_eq_zero
      (hc.commute_evalDerivation_dualDerivation hs)]

end TauCeti.ModuleConnection
