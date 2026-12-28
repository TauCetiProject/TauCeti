/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring.Factorization

/-!
# Inertia invariance of maps from valuation subrings

Let `A` be a valuation subring of a field `K` with Archimedean value group, and let a group
act on `K` by ring automorphisms. If `p` is nonzero in `K`,
`ValuationSubring.map_smul_eq_of_mem_inertiaGroup_of_charP` shows that inertia fixes every
map from `A` to a reduced semiring of characteristic `p`. No continuity is required.

## References

* Scholze and Weinstein, *Berkeley Lectures on p-adic Geometry*, Lemma 18.1.2 (geometric context).
* `ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one`.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) [MulArchimedean A.ValueGroup]
variable {p : ℕ}
variable {B : Type*} [Semiring B] [IsReduced B] [CharP B p]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ K]

/-- If `A` has Archimedean value group and `p` is nonzero in `K`, a map to a reduced
semiring of characteristic `p` takes the same value on an integral element and its
translate by an element of inertia. -/
theorem map_smul_eq_of_mem_inertiaGroup_of_charP (hp : (p : K) ≠ 0) (f : A →+* B)
    {σ : Γ} (hσ : σ ∈ A.inertiaGroup Γ) (x : A) :
    f ⟨σ • (x : K), A.smul_mem_of_mem_decompositionGroup Γ
      (A.inertiaGroup_le_decompositionGroup Γ hσ) x.property⟩ = f x := by
  obtain ⟨g, hg, _⟩ := A.existsUnique_residueFieldLift_of_charP hp f
  rw [← hg, RingHom.comp_apply, RingHom.comp_apply]
  apply congrArg g
  apply TauCeti.residue_eq_residue_iff.mpr
  apply (A.valuation_lt_one_iff _).mpr
  change A.valuation (σ • (x : K) - (x : K)) < 1
  simpa only [pow_one] using IsFrob.valuation_smul_sub_pow_lt_one Γ A
    ((A.mem_inertiaGroup_iff Γ).mp hσ) (x : K) (A.valuation_le_one x)

end ValuationSubring
