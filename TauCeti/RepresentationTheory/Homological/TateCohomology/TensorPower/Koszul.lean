/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Monomial
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.KoszulFactorPerm
import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import TauCeti.RepresentationTheory.Homological.TateCohomology.TensorPower.Basic

/-!
# Tate cohomology of the tensor power of a graded module

Let `𝒢` be a `ℤ`-grading of a `k`-module `M`, and let a group `G` act on a finite linear order `ι`.
Then `G` permutes the factors of the tensor power `⨂[k] _ : ι, M` with the Koszul signs, and
preserves the total degree. We compute the Tate cohomology of the part of total degree `t`
(`TauCeti.koszulFactorPermRep`), when `G` has prime order `p` and permutes `ι` transitively. Writing
`q` for the number of factors:

* if `t = q * s`, it is the Tate cohomology of the tensor power of the piece `M_s`, with the
  unsigned permutation of the factors (`TauCeti.TateCohomology.isIso_map_koszulFactorPermOfPiece`),
  provided that the sign character of `G` on `ι`, raised to the power `s`, is trivial in `k`. If
  `M_s` is free, this is the Tate cohomology of `M_s` with the trivial action
  (`TauCeti.TateCohomology.isIso_map_koszulFactorPermDiagonal`);
* if `q` does not divide `t`, it vanishes
  (`TauCeti.TateCohomology.isZero_tateCohomology_koszulFactorPermRep`).

The condition on the sign holds when `p = 0` in `k`
(`MulAction.intCast_sign_toPerm_zpow_eq_one_of_prime_card`): for odd `p` a group of order `p` acts
by even permutations, and for `p = 2` signs are trivial in `k`.

If `M` is the mod-`p` homology of a spectrum `B`, the Künneth theorem identifies the homology of the
`p`-fold smash power of `B` with the graded tensor power of `M`, with these signs. So this is the
computation of the input of the Tate spectral sequence of a smash power.

For the proof, `G` permutes the summands of the tensor power indexed by the multidegrees, and does
so freely on the nonconstant ones, which therefore do not contribute. A constant multidegree
`(s, …, s)` has total degree `q * s`, and its summand is the tensor power of `M_s`. The other pieces
of `M` need not be free.

## Main results

* `TauCeti.TateCohomology.isIso_map_koszulFactorPermOfPiece`,
  `TauCeti.TateCohomology.isIso_map_koszulFactorPermDiagonal` and
  `TauCeti.TateCohomology.isZero_tateCohomology_koszulFactorPermRep`: the computation described
  above.
* `TauCeti.TateCohomology.finrank_tateCohomology_koszulFactorPermRep`: if `p = 0` in `k` and `M_s`
  is free, every Tate cohomology group of the part of total degree `q * s` has the rank of `M_s`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. **221** (2018), §III.1.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Doc. Math. **17** (2012),
  for the Tate spectral sequence of a smash power.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MulAction Module

namespace TauCeti.TateCohomology

open TauCeti.PiTensorProduct

variable {k G ι M : Type u} [CommRing k] [Group G] [MulAction G ι] [Fintype ι]

variable [LinearOrder ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ)
  [Fintype G] [IsPretransitive G ι]

variable (G ι) in
/-- **Tate cohomology of a graded tensor power, off the diagonal.** Let `G` be a group of prime
order which permutes a finite set `ι` transitively, and let `M` be any graded module. In a total
degree `t` which is not a multiple of the number of factors, the tensor power has no Tate
cohomology. -/
theorem isZero_tateCohomology_koszulFactorPermRep (hG : (Nat.card G).Prime) {t : ℤ}
    (ht : ¬ (Fintype.card ι : ℤ) ∣ t) (n : ℤ) :
    IsZero (tateCohomology (koszulFactorPermRep G ι 𝒢 t) n) := by
  let := fixedSumAction G ι t
  refine isZero_of_isInternal (multidegreePiece (fun _ : ι ↦ 𝒢.piece) t)
    (isInternal_multidegreePiece _ t)
    (fun g _ _ hv ↦ koszulFactorPermRep_ρ_mem_multidegreePiece 𝒢 g hv) (fun p ↦ ?_) n
  refine stabilizer_fixedSumAction_eq_bot_of_prime_card G ι t hG ?_
  rintro ⟨s, hs⟩
  exact ht ⟨s, by simpa [← hs] using p.property.symm⟩

variable {s : ℤ}

/-- **Tate cohomology of a graded tensor power, in the degrees of the diagonal.** Let `G` be a group
of prime order which permutes a finite set `ι` transitively, let `M` be any graded module, and let
`s` be a degree. Assume that the `s`-th powers of the signs of the permutations of `ι` by `G` are
trivial in `k`. The inclusion of the tensor power of the degree-`s` piece of `M`, with the unsigned
permutation of the factors, in the part of total degree `card ι * s` of the tensor power of `M`
induces an isomorphism on Tate cohomology in every degree. -/
theorem isIso_map_koszulFactorPermOfPiece (hG : (Nat.card G).Prime)
    (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)
    (n : ℤ) : IsIso ((tateCohomologyFunctor n).map (koszulFactorPermOfPiece 𝒢 hsign)) := by
  let := fixedSumAction G ι (Fintype.card ι * s)
  refine isIso_map_of_isInternal _ (koszulFactorPermToPiece 𝒢 hsign)
    (koszulFactorPermOfPiece_comp_koszulFactorPermToPiece 𝒢 hsign)
    (multidegreePiece (fun _ : ι ↦ 𝒢.piece) _) (isInternal_multidegreePiece _ _)
    (fun g _ _ hv ↦ koszulFactorPermRep_ρ_mem_multidegreePiece 𝒢 g hv) (fun p hp v hv ↦ ?_) n
  refine koszulFactorPermOfPiece_hom_koszulFactorPermToPiece_hom_of_mem_multidegreePiece 𝒢 hsign
    (fun i ↦ ?_) hv
  have : Nonempty ι := ⟨i⟩
  -- A constant multidegree of total degree `card ι * s` is `(s, …, s)`.
  obtain ⟨r, hr⟩ := not_imp_comm.1 (stabilizer_fixedSumAction_eq_bot_of_prime_card G ι _ hG) hp
  have h : (Fintype.card ι : ℤ) * r = Fintype.card ι * s := by
    rw [← p.property, ← hr]
    simp
  rw [← hr, Function.const_apply]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h

variable (G ι) [Nonempty ι]

/-- **Tate cohomology of a graded tensor power with a free piece.** Let `G` be a group of prime
order which permutes a finite set `ι` transitively, let `M` be a graded module, and let `c` be a
basis of its degree-`s` piece. Assume that the `s`-th powers of the signs of the permutations of `ι`
by `G` are trivial in `k`. The diagonal `c j ↦ ⨂ₜ i, c j` induces an isomorphism from the Tate
cohomology of the degree-`s` piece, with the trivial action, to that of the part of total degree
`card ι * s` of the tensor power. -/
theorem isIso_map_koszulFactorPermDiagonal (hG : (Nat.card G).Prime) {J : Type*}
    (c : Basis J k (𝒢.piece s))
    (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)
    (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map (koszulFactorPermDiagonal G ι 𝒢 c hsign)) := by
  have := isIso_map_factorPermDiagonal G ι c hG n
  have := isIso_map_koszulFactorPermOfPiece 𝒢 hG hsign n
  rw [koszulFactorPermDiagonal_def, Functor.map_comp]
  infer_instance

/-- If the order of `G` is a prime which vanishes in `k`, and `G` permutes `ι` transitively, then
every Tate cohomology group of the part of total degree `card ι * s` of the tensor power of a graded
module `M`, whose degree-`s` piece is free, has the rank of this piece. -/
theorem finrank_tateCohomology_koszulFactorPermRep (hG : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (s : ℤ) [Module.Free k (𝒢.piece s)] (n : ℤ) :
    finrank k (tateCohomology (koszulFactorPermRep G ι 𝒢 (Fintype.card ι * s)) n) =
      finrank k (𝒢.piece s) := by
  have hsign := intCast_sign_toPerm_zpow_eq_one_of_prime_card (A := ι) hG hk s
  have := isIso_map_koszulFactorPermOfPiece 𝒢 hG hsign n
  rw [← (asIso ((tateCohomologyFunctor n).map
    (koszulFactorPermOfPiece 𝒢 hsign))).toLinearEquiv.finrank_eq]
  exact finrank_tateCohomology_factorPermRep k G ι (𝒢.piece s) hG hk n

end TauCeti.TateCohomology
