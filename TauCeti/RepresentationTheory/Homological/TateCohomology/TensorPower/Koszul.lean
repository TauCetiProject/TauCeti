/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.LinearAlgebra.PiTensorProduct.KoszulReindex
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Monomial
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Algebra.Group.Action.End
import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import TauCeti.LinearAlgebra.PiTensorProduct.Decomposition
import TauCeti.RepresentationTheory.Homological.TateCohomology.CyclicTrivial

/-!
# Tate cohomology of the tensor power of a graded module

Let `𝒢` be a `ℤ`-grading of a `k`-module `M`, and let a group `G` act on a finite linear order `ι`.
Then `G` permutes the factors of the tensor power `⨂[k] _ : ι, M` with the Koszul signs, and
preserves the total degree. We compute the Tate cohomology of the part of total degree `t`, when `G`
has prime order `p` and permutes `ι` transitively. Writing `q` for the number of factors:

* if `t = q * s` and `M` has a homogeneous basis, it is the Tate cohomology of the piece
  `M_s` with the trivial action (`TauCeti.TateCohomology.isIso_map_koszulTensorPowerDiagonal`),
  provided that the sign character of `G` on `ι`, raised to the power `s`, is trivial in `k`;
* if `q` does not divide `t`, it vanishes
  (`TauCeti.TateCohomology.isZero_koszulTensorPowerRep`).

The condition on the sign holds when `p = 0` in `k`
(`MulAction.intCast_sign_toPerm_zpow_of_prime_card`): for odd `p` a group of order `p` acts by even
permutations, and for `p = 2` signs are trivial in `k`.

If `M` is the mod-`p` homology of a spectrum `B`, the Künneth theorem identifies the homology of the
`p`-fold smash power of `B` with the graded tensor power of `M`, with these signs. So this is the
computation of the input of the Tate spectral sequence of a smash power.

As in the ungraded case, the homogeneous basis gives a basis of words for the tensor power, which
`G` permutes up to sign, freely on the nonconstant words. A constant word has total degree
`q * s`, where `s` is the degree of its letter. The vanishing in the other degrees needs no basis:
there `G` freely permutes the summands of the tensor power indexed by the multidegrees.

## Main definitions

* `TauCeti.koszulTensorPowerRep G ι 𝒢 t`: the representation of `G` on the part of total degree `t`
  of the tensor power, with Koszul signs.
* `TauCeti.diagonalTensor`: the tensor `⨂ₜ i, x`, for `x` in `M_s`, in total degree `q * s`.
* `TauCeti.koszulTensorPowerDiagonal`: for a basis `c` of `M_s`, the morphism `c j ↦ ⨂ₜ i, c j`
  from `M_s` with the trivial action to the part of total degree `q * s`.

## Main results

* `TauCeti.TateCohomology.isIso_map_koszulTensorPowerDiagonal` and
  `TauCeti.TateCohomology.isZero_koszulTensorPowerRep`: the computation described above.
* `TauCeti.TateCohomology.finrank_koszulTensorPowerRep`: if `p = 0` in `k`, every Tate cohomology
  group of the part of total degree `q * s` has the rank of `M_s`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. **221** (2018), §III.1.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Doc. Math. **17** (2012),
  for the Tate spectral sequence of a smash power.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MulAction Module
open scoped TensorProduct

namespace TauCeti

open TauCeti.PiTensorProduct

variable {k : Type u} (G ι : Type u) {M : Type u} [CommRing k] [Group G] [MulAction G ι]
  [Fintype ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ)

/-- The diagonal tensor `⨂ₜ i, x` of an element of degree `s`, in total degree `card ι * s`. -/
def diagonalTensor {s : ℤ} (x : 𝒢.piece s) :
    totalDegreePiece ι (fun _ ↦ 𝒢.piece) (Fintype.card ι * s) :=
  ⟨⨂ₜ[k] _ : ι, (x : M), by
    simpa using tprod_mem_totalDegreePiece_const (ℳ := fun _ : ι ↦ 𝒢.piece) s fun _ ↦ x.property⟩

/-- The underlying tensor of `diagonalTensor`. -/
@[simp]
theorem coe_diagonalTensor {s : ℤ} (x : 𝒢.piece s) :
    (diagonalTensor ι 𝒢 x : ⨂[k] _ : ι, M) = ⨂ₜ[k] _ : ι, (x : M) :=
  (rfl)

variable [LinearOrder ι]

/-- The part of total degree `t` of the tensor power `⨂[k] _ : ι, M` of a graded module, as a
representation of a group `G` acting on `ι`: `g` moves the factor in the slot `i` to the slot
`g • i`, with the Koszul sign. -/
abbrev koszulTensorPowerRep (t : ℤ) : Rep.{u} k G :=
  Rep.of <| Representation.subrepresentation
    ((koszulReindexRepresentation 𝒢).comp (toPermHom G ι))
    (totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) fun g z hz ↦ by
      simpa using (isHomogeneous_koszulReindex 𝒢 (toPermHom G ι g)).map_mem hz

/-- A group element acts on the part of total degree `t` by the Koszul-signed reindexing. -/
theorem coe_koszulTensorPowerRep_ρ (t : ℤ) (g : G)
    (z : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) :
    ((koszulTensorPowerRep G ι 𝒢 t).ρ g z : ⨂[k] _ : ι, M) = koszulReindex 𝒢 (toPerm g) z :=
  LinearMap.congr_fun (koszulReindexRepresentation_apply 𝒢 (toPermHom G ι g)) (z : ⨂[k] _ : ι, M)

variable {J : Type*}

variable {G} in
/-- On the diagonal tensor of an element of degree `s`, a group element acts by the `s`-th power of
the sign of its permutation of the factors. -/
theorem koszulTensorPowerRep_ρ_diagonalTensor {s : ℤ} (x : 𝒢.piece s) (g : G) :
    (koszulTensorPowerRep G ι 𝒢 _).ρ g (diagonalTensor ι 𝒢 x) =
      (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) • diagonalTensor ι 𝒢 x := by
  refine Subtype.ext ?_
  rw [coe_koszulTensorPowerRep_ρ, coe_diagonalTensor,
    koszulReindex_tprod_of_mem 𝒢 _ fun _ ↦ x.property, Equiv.Perm.reindexKoszulSign_const,
    Submodule.coe_smul, coe_diagonalTensor, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- **The diagonal of a basis of a homogeneous piece.** Let `c` be a basis of the degree-`s` piece
of `M`. If the `s`-th powers of the signs of the permutations of `ι` by `G` are trivial in `k`, then
`c j ↦ ⨂ₜ i, c j` is a morphism from the piece, with the trivial action, to the part of total degree
`card ι * s` of the tensor power. -/
def koszulTensorPowerDiagonal {s : ℤ} (c : Basis J k (𝒢.piece s))
    (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1) :
    Rep.trivial k G (𝒢.piece s) ⟶ koszulTensorPowerRep G ι 𝒢 (Fintype.card ι * s) :=
  Rep.ofHom <| (c.constr k fun j ↦ diagonalTensor ι 𝒢 (c j)).intertwiningMap_of_isIntertwiningMap
    _ _ fun g v ↦ by
      have h : (koszulTensorPowerRep G ι 𝒢 _).ρ g ∘ₗ c.constr k (fun j ↦ diagonalTensor ι 𝒢 (c j)) =
          c.constr k fun j ↦ diagonalTensor ι 𝒢 (c j) :=
        c.ext fun j ↦ by
          rw [LinearMap.comp_apply, Basis.constr_basis, koszulTensorPowerRep_ρ_diagonalTensor,
            hsign, one_smul]
      exact (LinearMap.congr_fun h v).symm

/-- The diagonal sends the basis vector `c j` to the diagonal tensor `⨂ₜ i, c j`. -/
@[simp]
theorem koszulTensorPowerDiagonal_hom_basis {s : ℤ} (c : Basis J k (𝒢.piece s))
    (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)
    (j : J) : (koszulTensorPowerDiagonal G ι 𝒢 c hsign).hom (c j) = diagonalTensor ι 𝒢 (c j) :=
  c.constr_basis k _ j

/-! ### The basis of words -/

section Words

variable {𝒢} (b : Basis J k M) (d : J → ℤ) (hb : ∀ j, b j ∈ 𝒢.piece (d j)) (t : ℤ)

/-- The words of total degree `t` in the letters of a homogeneous basis, as a basis of the part of
total degree `t` of the tensor power. -/
private def wordBasis : Basis {w : ι → J // ∑ i, d (w i) = t} k
    (totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) :=
  (Basis.piTensorProduct fun _ : ι ↦ b).decompositionPiece (fun w ↦ ∑ i, d (w i)) _
    (fun w ↦ by
      rw [Basis.piTensorProduct_apply]
      exact tprod_mem_totalDegreePiece fun i ↦ hb (w i)) t

omit [LinearOrder ι] in
private theorem coe_wordBasis (w : {w : ι → J // ∑ i, d (w i) = t}) :
    (wordBasis ι b d hb t w : ⨂[k] _ : ι, M) = ⨂ₜ[k] i, b (w.val i) := by
  rw [wordBasis, Basis.coe_decompositionPiece_apply, Basis.piTensorProduct_apply]

/-- `G` acts on the words of total degree `t` by permuting the letters. -/
private abbrev wordAction : MulAction G {w : ι → J // ∑ i, d (w i) = t} :=
  let := arrowAction (G := G) (A := ι) (B := J)
  { smul g w := ⟨g • w.val,
      (Equiv.sum_comp (toPerm g⁻¹) fun i ↦ d (w.val i)).trans w.property⟩
    one_smul w := Subtype.ext (one_smul G w.val)
    mul_smul g h w := Subtype.ext (mul_smul g h w.val) }

omit [LinearOrder ι] in
private theorem coe_wordAction_smul (g : G) (w : {w : ι → J // ∑ i, d (w i) = t}) :
    letI := arrowAction (G := G) (A := ι) (B := J)
    letI := wordAction G ι d t
    (g • w).val = g • w.val :=
  rfl

private theorem exists_ρ_wordBasis (g : G) (w : {w : ι → J // ∑ i, d (w i) = t}) :
    letI := wordAction G ι d t
    ∃ u : k, (koszulTensorPowerRep G ι 𝒢 t).ρ g (wordBasis ι b d hb t w) =
      u • wordBasis ι b d hb t (g • w) := by
  let := wordAction G ι d t
  refine ⟨((toPerm g : Equiv.Perm ι).reindexKoszulSign fun i ↦ d (w.val i) : ℤ), Subtype.ext ?_⟩
  rw [coe_koszulTensorPowerRep_ρ, coe_wordBasis,
    koszulReindex_tprod_of_mem 𝒢 _ fun i ↦ hb (w.val i), Submodule.coe_smul, coe_wordBasis,
    Int.cast_smul_eq_zsmul, Units.smul_def]
  simp only [coe_wordAction_smul, arrowAction_smul_apply, toPerm_symm_apply]

omit [LinearOrder ι] in
private theorem stabilizer_word_eq_bot [IsPretransitive G ι] [Nonempty ι]
    (hG : (Nat.card G).Prime) (w : {w : ι → J // ∑ i, d (w i) = t})
    (hw : w.val ∉ Set.range (Function.const ι)) :
    letI := wordAction G ι d t
    stabilizer G w = ⊥ := by
  let := wordAction G ι d t
  let := arrowAction (G := G) (A := ι) (B := J)
  rw [← stabilizer_arrowAction_eq_bot_of_prime_card hG hw]
  ext g
  exact Subtype.ext_iff

end Words

/-! ### The decomposition by multidegrees -/

section Multidegree

variable (t : ℤ)

/-- The part of multidegree `p` of the part of total degree `t = ∑ i, p i` of the tensor power. -/
private def multidegreePiece (p : {p : ι → ℤ // ∑ i, p i = t}) :
    Submodule k (totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) :=
  LinearMap.range ((totalDegreePieceEquiv (fun _ : ι ↦ 𝒢.piece) t).symm.toLinearMap ∘ₗ
    DirectSum.lof k _ (fun p : {p : ι → ℤ // ∑ i, p i = t} ↦ ⨂[k] i, 𝒢.piece (p.val i)) p)

omit [LinearOrder ι] in
private theorem isInternal_multidegreePiece : DirectSum.IsInternal (multidegreePiece ι 𝒢 t) :=
  DirectSum.isInternal_of_lof
    (fun p ↦ LinearEquiv.ofInjective _
      ((totalDegreePieceEquiv (fun _ : ι ↦ 𝒢.piece) t).symm.injective.comp
        (DirectSum.of_injective p)))
    (totalDegreePieceEquiv (fun _ : ι ↦ 𝒢.piece) t).symm
    fun _ _ ↦ rfl

/-- A group element permutes the multidegrees. -/
private theorem ρ_mem_multidegreePiece (g : G) (p : {p : ι → ℤ // ∑ i, p i = t})
    {v : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t} (hv : v ∈ multidegreePiece ι 𝒢 t p) :
    letI := wordAction G ι (fun j : ℤ ↦ j) t
    (koszulTensorPowerRep G ι 𝒢 t).ρ g v ∈ multidegreePiece ι 𝒢 t (g • p) := by
  let := wordAction G ι (fun j : ℤ ↦ j) t
  obtain ⟨y, rfl⟩ := hv
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have hx (i : ι) : (x ((toPerm g).symm i) : M) ∈ 𝒢.piece ((g • p).val i) :=
      (x ((toPerm g).symm i)).property
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ r ⟨((((toPerm g : Equiv.Perm ι).reindexKoszulSign p.val : ℤ) : k) •
      ⨂ₜ[k] i, (⟨x ((toPerm g).symm i), hx i⟩ : 𝒢.piece ((g • p).val i))), Subtype.ext ?_⟩
    rw [map_smul, Submodule.coe_smul, coe_koszulTensorPowerRep_ρ, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_totalDegreePieceEquiv_symm_lof_tprod, coe_totalDegreePieceEquiv_symm_lof_tprod,
      koszulReindex_tprod_of_mem 𝒢 _ fun i ↦ (x i).property, Int.cast_smul_eq_zsmul,
      Units.smul_def]
  | add y z hy hz =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hy hz

end Multidegree

namespace TateCohomology

variable [Fintype G] [Nonempty ι] [IsPretransitive G ι]

/-- **Tate cohomology of a graded tensor power, in the degrees of the diagonal.** Let `G` be a group
of prime order which permutes a finite set `ι` transitively, let `M` be a graded module with a
homogeneous basis `b`, with `b j` in degree `d j`, and let `s` be a degree. Assume that the `s`-th
powers of the signs of the permutations of `ι` by `G` are trivial in `k`. The diagonal
`b j ↦ ⨂ₜ i, b j` induces an isomorphism from the Tate cohomology of the degree-`s` piece of `M`,
with the trivial action, to that of the part of total degree `card ι * s` of the tensor power. -/
theorem isIso_map_koszulTensorPowerDiagonal (hG : (Nat.card G).Prime) (b : Basis J k M) (d : J → ℤ)
    (hb : ∀ j, b j ∈ 𝒢.piece (d j)) (s : ℤ)
    (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)
    (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map
      (koszulTensorPowerDiagonal G ι 𝒢 (𝒢.basisPiece b d hb s) hsign)) := by
  let := wordAction G ι d (Fintype.card ι * s)
  refine isIso_map_of_monomialBasis _ (𝒢.basisPiece b d hb s) (wordBasis ι b d hb _)
    (e := fun j ↦ ⟨Function.const ι j.val, by simp [j.property]⟩)
    (fun i j h ↦ Subtype.ext (Function.const_injective (congrArg Subtype.val h))) (fun j ↦ ?_)
    (exists_ρ_wordBasis G ι b d hb _)
    (fun w hw ↦ stabilizer_word_eq_bot G ι d _ hG w ?_) n
  · refine (koszulTensorPowerDiagonal_hom_basis G ι 𝒢 _ hsign j).trans (Subtype.ext ?_)
    rw [coe_diagonalTensor, coe_wordBasis, InternalGrading.coe_basisPiece_apply]
    simp only [Function.const_apply]
  · -- A constant word of total degree `card ι * s` has a letter of degree `s`.
    rintro ⟨j, hj⟩
    refine hw ⟨⟨j, ?_⟩, Subtype.ext hj⟩
    have h := w.property
    simpa [← hj] using h

omit [Nonempty ι] in
/-- **Tate cohomology of a graded tensor power, off the diagonal.** Let `G` be a group of prime
order which permutes a finite set `ι` transitively, and let `M` be any graded module. In a total
degree `t` which is not a multiple of the number of factors, the tensor power has no Tate
cohomology. -/
theorem isZero_koszulTensorPowerRep (hG : (Nat.card G).Prime) {t : ℤ}
    (ht : ¬ (Fintype.card ι : ℤ) ∣ t) (n : ℤ) :
    IsZero (tateCohomology (koszulTensorPowerRep G ι 𝒢 t) n) := by
  let := wordAction G ι (fun j : ℤ ↦ j) t
  refine isZero_of_isInternal (multidegreePiece ι 𝒢 t) (isInternal_multidegreePiece ι 𝒢 t)
    (fun g p v hv ↦ ρ_mem_multidegreePiece G ι 𝒢 t g p hv) (fun p ↦ ?_) n
  cases isEmpty_or_nonempty ι
  · -- Without factors, the total degree is zero.
    exact absurd p.property fun h ↦ ht (by simp [← h])
  · refine stabilizer_word_eq_bot G ι (fun j : ℤ ↦ j) t hG p ?_
    rintro ⟨s, hs⟩
    exact ht ⟨s, by simpa [← hs] using p.property.symm⟩

/-- If the order of `G` is a prime which vanishes in `k`, and `G` permutes `ι` transitively, then
every Tate cohomology group of the part of total degree `card ι * s` of the tensor power of a graded
module `M` with free pieces has the rank of the degree-`s` piece of `M`. -/
theorem finrank_koszulTensorPowerRep [∀ p, Module.Free k (𝒢.piece p)] (hG : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (s n : ℤ) :
    finrank k (tateCohomology (koszulTensorPowerRep G ι 𝒢 (Fintype.card ι * s)) n) =
      finrank k (𝒢.piece s) := by
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  have := isCyclic_of_prime_card (α := G) rfl
  have hb := 𝒢.isInternal.collectedBasis_mem fun p ↦ Free.chooseBasis k (𝒢.piece p)
  have := isIso_map_koszulTensorPowerDiagonal G ι 𝒢 hG _ _ hb s
    (intCast_sign_toPerm_zpow_of_prime_card hG hk s) n
  rw [← (asIso ((tateCohomologyFunctor n).map (koszulTensorPowerDiagonal G ι 𝒢
    (𝒢.basisPiece _ _ hb s)
      (intCast_sign_toPerm_zpow_of_prime_card hG hk s)))).toLinearEquiv.finrank_eq]
  exact Rep.FiniteCyclicGroup.finrank_tateCohomology_trivial_of_isTorsionBy k (𝒢.piece s)
    (fun m ↦ by rw [hk, zero_smul]) n

end TateCohomology

end TauCeti
