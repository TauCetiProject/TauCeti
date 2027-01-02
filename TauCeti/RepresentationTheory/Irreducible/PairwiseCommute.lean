/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Irreducible representations with commuting operators

A finite-dimensional irreducible representation whose operators `ρ g` commute pairwise and have
all their eigenvalues in the base field is a line: the operators have a common eigenvector
(`TauCeti.exists_jointEigenvector_of_pairwise_commute`), whose line is a nonzero
subrepresentation (`Representation.isAtom_lineSubrepresentation`), hence everything. For a
commutative monoid over an algebraically closed field this is Mathlib's
`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`; here the field is arbitrary and
only the operators are required to commute.

In infinite dimension the operators may have no eigenvalues. There the conclusion of Schur's lemma
serves instead: if every intertwining endomorphism is a scalar, then so is every `ρ g`.

The result cannot sit next to `Representation.lineSubrepresentation` in
`TauCeti.RepresentationTheory.Subrepresentation.Eigenvector`, because
`TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists` imports that file transitively.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute`: a finite-dimensional
  irreducible representation whose operators commute and have all their eigenvalues in `k` is a
  line.
* `IsIrreducible.finrank_eq_one_of_pairwise_commute_of_algebraMap_intertwiningMap_surjective`: an
  irreducible representation whose operators commute and whose intertwining endomorphisms are
  scalars is a line, whatever its dimension.
* `IsIrreducible.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_surjective`: in
  particular, so is an irreducible representation of a commutative monoid with scalar endomorphisms.
* `Representation.IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_of_pow_eq_one`: an
  irreducible representation of a group by commuting operators `ρ g` with `ρ g ^ n = 1` is a linear
  character when `k` contains a primitive `n`-th root of unity. It need not be assumed
  finite-dimensional.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V}

/-- **An irreducible representation with commuting triangularizable operators is a line.** If the
operators `ρ g` of a finite-dimensional irreducible representation commute pairwise and all their
eigenvalues lie in `k`, the representation is one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute (h : ρ.IsIrreducible)
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g'))
    (htri : ∀ g, ⨆ μ, Module.End.maxGenEigenspace (ρ g) μ = ⊤) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨χ, v, hv, hχ⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute (fun g ↦ ρ g) hc htri
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦
    ⟨χ g, Module.End.mem_eigenspace_iff.1 (hχ g)⟩

omit [FiniteDimensional k V] in
/-- **An irreducible representation by commuting operators with scalar endomorphisms is a line.**
No finiteness is assumed. The hypothesis `h` is the conclusion of Schur's lemma. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute_of_algebraMap_intertwiningMap_surjective
    (hρ : ρ.IsIrreducible) (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g')) : finrank k V = 1 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hρ.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  -- As the operators commute, `ρ g` is an intertwining map.
  obtain ⟨c, hgc⟩ := h ((ρ g).intertwiningMap_of_isIntertwiningMap ρ ρ fun g' w ↦ by
    rcases eq_or_ne g g' with rfl | hg
    · rfl
    · simpa using LinearMap.congr_fun (hc hg).eq w)
  exact ⟨c, by simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hgc v).symm⟩

omit [FiniteDimensional k V] in
/-- **Irreducible representations of commutative monoids are lines**, if their endomorphisms are the
scalars. -/
theorem IsIrreducible.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_surjective
    [IsMulCommutative G] (hρ : ρ.IsIrreducible)
    (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) : finrank k V = 1 :=
  hρ.finrank_eq_one_of_pairwise_commute_of_algebraMap_intertwiningMap_surjective h
    fun g g' _ ↦ ((commute_iff_eq g g').2 (mul_comm' g g')).map ρ

omit [FiniteDimensional k V] in
/-- **An irreducible representation by commuting operators of exponent `n` is a linear character**,
over a field containing a primitive `n`-th root of unity. No finiteness of the group or of the
representation is assumed. -/
theorem IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_of_pow_eq_one {G : Type*} [Group G]
    {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g')) {n : ℕ} [NeZero n] {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (hn : ∀ g, ρ g ^ n = 1) :
    ∃ χ : G →* kˣ, Nonempty (ρ.Equiv (ofLinearCharacter χ)) := by
  have := h.nontrivial
  -- Each `ρ g` has an eigenvalue in `k`, so it is a scalar by Schur's lemma.
  have hscalar (g : G) : ∃ c : k, ∀ v, ρ g v = c • v := by
    obtain ⟨c, hgc⟩ := Module.End.exists_hasEigenvalue_of_genEigenspace_eq_top 1
      (Module.End.iSup_eigenspace_eq_top_of_pow_eq_one hζ (hn g))
    refine ⟨c, h.forall_apply_eq_smul_of_hasEigenvalue (ρ g) (fun g' w ↦ ?_) hgc⟩
    rcases eq_or_ne g g' with rfl | hg
    · rfl
    · simpa using LinearMap.congr_fun (hc hg).eq w
  choose c hc using hscalar
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨ρ.unitHomOfJointEigenvector c v hv fun g ↦ Module.End.mem_eigenspace_iff.mpr (hc g v),
    (h.nonempty_equiv_ofLinearCharacter_iff _).mpr fun g ↦ LinearMap.ext fun w ↦ ?_⟩
  simpa using hc g w

end Representation
