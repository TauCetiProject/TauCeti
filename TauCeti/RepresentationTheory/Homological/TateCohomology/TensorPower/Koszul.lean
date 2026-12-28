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
  (`TauCeti.TateCohomology.isZero_koszulFactorPermRep`).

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
  `TauCeti.TateCohomology.isZero_koszulFactorPermRep`: the computation described above.
* `TauCeti.TateCohomology.finrank_koszulFactorPermRep`: if `p = 0` in `k` and `M_s` is free, every
  Tate cohomology group of the part of total degree `q * s` has the rank of `M_s`.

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

/-! ### The action on multidegrees -/

section Multidegree

variable (G ι) (t : ℤ)

/-- The multidegrees of total degree `t` are stable under the permutations of the factors. -/
private def multidegreeSubMulAction :
    letI := arrowAction (G := G) (A := ι) (B := ℤ)
    SubMulAction G (ι → ℤ) :=
  letI := arrowAction (G := G) (A := ι) (B := ℤ)
  { carrier := {p | ∑ i, p i = t}
    smul_mem' := fun g p hp ↦ (Equiv.sum_comp (toPerm g⁻¹) p).trans hp }

/-- `G` acts on the multidegrees of total degree `t` by permuting the factors. The index type of
`multidegreePiece` is the coercion to a type of `multidegreeSubMulAction`, written out. -/
private abbrev multidegreeAction : MulAction G {p : ι → ℤ // ∑ i, p i = t} :=
  letI := arrowAction (G := G) (A := ι) (B := ℤ)
  inferInstanceAs (MulAction G (multidegreeSubMulAction G ι t))

private theorem multidegreeAction_smul_apply (g : G) (p : {p : ι → ℤ // ∑ i, p i = t}) (i : ι) :
    letI := multidegreeAction G ι t
    (g • p).val i = p.val (g⁻¹ • i) := by
  let := arrowAction (G := G) (A := ι) (B := ℤ)
  exact (congrFun (SubMulAction.val_smul (p := multidegreeSubMulAction G ι t) g p) i).trans
    (arrowAction_smul_apply g p.val i)

private theorem stabilizer_multidegree_eq_bot [IsPretransitive G ι] [Nonempty ι]
    (hG : (Nat.card G).Prime) (p : {p : ι → ℤ // ∑ i, p i = t})
    (hp : p.val ∉ Set.range (Function.const ι)) :
    letI := multidegreeAction G ι t
    stabilizer G p = ⊥ := by
  let := arrowAction (G := G) (A := ι) (B := ℤ)
  exact (SubMulAction.stabilizer_of_subMul (p := multidegreeSubMulAction G ι t) p).trans
    (stabilizer_arrowAction_eq_bot_of_prime_card hG hp)

end Multidegree

variable [LinearOrder ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ)
  [Fintype G] [IsPretransitive G ι]

variable (G ι) in
/-- **Tate cohomology of a graded tensor power, off the diagonal.** Let `G` be a group of prime
order which permutes a finite set `ι` transitively, and let `M` be any graded module. In a total
degree `t` which is not a multiple of the number of factors, the tensor power has no Tate
cohomology. -/
theorem isZero_koszulFactorPermRep (hG : (Nat.card G).Prime) {t : ℤ}
    (ht : ¬ (Fintype.card ι : ℤ) ∣ t) (n : ℤ) :
    IsZero (tateCohomology (koszulFactorPermRep G ι 𝒢 t) n) := by
  let := multidegreeAction G ι t
  refine isZero_of_isInternal (multidegreePiece (fun _ : ι ↦ 𝒢.piece) t)
    (isInternal_multidegreePiece _ t) (fun g p v hv ↦ koszulFactorPermRep_ρ_mem_multidegreePiece 𝒢 g
      (multidegreeAction_smul_apply G ι t g p) hv) (fun p ↦ ?_) n
  cases isEmpty_or_nonempty ι
  · -- Without factors, the total degree is zero.
    exact absurd p.property fun h ↦ ht (by simp [← h])
  · refine stabilizer_multidegree_eq_bot G ι t hG p ?_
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
  let := multidegreeAction G ι (Fintype.card ι * s)
  refine isIso_map_of_isInternal _ (koszulFactorPermToPiece 𝒢 hsign)
    (koszulFactorPermOfPiece_comp_koszulFactorPermToPiece 𝒢 hsign)
    (multidegreePiece (fun _ : ι ↦ 𝒢.piece) _) (isInternal_multidegreePiece _ _)
    (fun g p v hv ↦ koszulFactorPermRep_ρ_mem_multidegreePiece 𝒢 g
      (multidegreeAction_smul_apply G ι _ g p) hv) (fun p hp v hv ↦ ?_) n
  refine koszulFactorPermOfPiece_hom_koszulFactorPermToPiece_hom 𝒢 hsign (fun i ↦ ?_) hv
  have : Nonempty ι := ⟨i⟩
  -- A constant multidegree of total degree `card ι * s` is `(s, …, s)`.
  obtain ⟨r, hr⟩ := not_imp_comm.1 (stabilizer_multidegree_eq_bot G ι _ hG p) hp
  have h := p.property
  simpa [← hr] using h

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
theorem finrank_koszulFactorPermRep (hG : (Nat.card G).Prime) (hk : (Nat.card G : k) = 0) (s : ℤ)
    [Module.Free k (𝒢.piece s)] (n : ℤ) :
    finrank k (tateCohomology (koszulFactorPermRep G ι 𝒢 (Fintype.card ι * s)) n) =
      finrank k (𝒢.piece s) := by
  have hsign := intCast_sign_toPerm_zpow_eq_one_of_prime_card (A := ι) hG hk s
  have := isIso_map_koszulFactorPermOfPiece 𝒢 hG hsign n
  rw [← (asIso ((tateCohomologyFunctor n).map
    (koszulFactorPermOfPiece 𝒢 hsign))).toLinearEquiv.finrank_eq]
  exact finrank_factorPermRep k G ι (𝒢.piece s) hG hk n

end TauCeti.TateCohomology
