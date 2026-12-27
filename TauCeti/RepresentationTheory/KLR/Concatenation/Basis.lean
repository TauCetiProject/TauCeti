/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
import TauCeti.RepresentationTheory.KLR.Content.Basic

/-!
# The quiver Hecke algebra is free over a concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`), and fix a reduced expression `û` of each
`(n, m)`-shuffle `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. This file
proves that `Rₙ₊ₘ` is a free right `Rₙ ⊗ Rₘ`-module, acting through `ι`, with basis the `ψ_û`:
every element of `Rₙ₊ₘ` is uniquely a sum `∑_u ψ_û ι(x_u)` with `x_u ∈ Rₙ ⊗ Rₘ`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv` and
`TauCeti.KLR.QuiverHeckeAlgebra.existsUnique_sum_psi_mul_concat_eq`). The coordinates are right
linear (`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv_symm_mul_concat`), so an element
`z` with `z ι(c) = z` for an idempotent `c` has coordinates with `x_u c = x_u`. For
`c = e_ν ⊗ e_ν′`, with `ι(c) = e(ν, ν′)`, this is the all-content form of the freeness of
`R(ν + ν′)e(ν, ν′)` over `R(ν) ⊗ R(ν′)` on the `ψ_û e(ν, ν′)`, the input for exactness of
induction. This is the ungraded right-module counterpart of Khovanov–Lauda, Proposition 2.16,
which is stated for the left modules `e(ν, ν′)R(ν + ν′)`. The coordinate at `u = 1` shows that
`ι` is injective (`TauCeti.KLR.QuiverHeckeAlgebra.concat_injective`).

Reflecting diagrams horizontally (`TauCeti.KLR.QuiverHeckeAlgebra.reverseOpEquiv`), which
reverses products of crossings and reflects both factors of a concatenation, gives the left-module
version: `Rₙ₊ₘ` is a free left `Rₙ ⊗ Rₘ`-module, acting through `ι`, with basis the `ψ_(ûʳᵉᵛ)`
(`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis`), so every element of `Rₙ₊ₘ` is uniquely a
sum `∑_u ι(x_u) ψ_(ûʳᵉᵛ)` (`TauCeti.KLR.QuiverHeckeAlgebra.existsUnique_sum_concat_mul_psi_eq`).
Here `ûʳᵉᵛ`, the word `û` read backwards, is a reduced expression of `u⁻¹`. This is the ungraded,
all-content form of Khovanov–Lauda, Proposition 2.16.

The coefficient ring is any commutative ring, and the parameters need not be homogeneous.

## Implementation notes

Concatenation sends a tensor product of normal forms `ψ_ω y^a e(i) ⊗ ψ_ω′ y^b e(j)` to the normal
form of the shifted concatenated word, the concatenated exponent and the concatenated sequence
(`TauCeti.KLR.QuiverHeckeAlgebra.concat_tmul_psi_mul_monomial_mul_e`). Every permutation of
`Fin (n + m)` is uniquely `u (σ ⊕ τ)` with `u` a shuffle
(`TauCeti.minimalCosetRepProdFinSumPermEquiv`), with lengths adding, so `û` followed by reduced
words of `σ` and `τ` on the two blocks is reduced. Hence the map `x ↦ ∑_u ψ_û ι(x_u)` sends the
product of the tensor product bases of `Rₙ ⊗ Rₘ` bijectively onto the quiver Hecke basis of
`Rₙ₊ₘ` for these reduced expressions (`TauCeti.KLR.QuiverHeckeAlgebra.basisOfReducedWords`),
matching indices through `TauCeti.KLR.QuiverHeckeAlgebra.shuffleBasisIndexEquiv`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16.
* R. Rouquier, *2-Kac–Moody algebras*, Proposition 3.12.
-/

public section

noncomputable section

open scoped TensorProduct

open MvPolynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- **The quiver Hecke algebra is free over a concatenation.** For any choice of reduced
expressions `ω u` of the `(n, m)`-shuffles `u`, the map `x ↦ ∑_u ψ_(ω u) ι(x_u)` is bijective. -/
theorem shuffleConcatMap_bijective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Bijective (shuffleConcatMap P ω) := by
  classical
  let bn := basisOfReducedWords P n (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord
  let bm := basisOfReducedWords P m (permCoxeterSystem m).reducedWord
    (permCoxeterSystem m).isReduced_reducedWord (permCoxeterSystem m).wordProd_reducedWord
  let B := Pi.basis fun _ :
    {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} ↦
      bn.tensorProduct bm
  let big := basisOfReducedWords P (n + m) (shuffleBlockWord ω)
    (isReduced_shuffleBlockWord ω hω hprod)
    (wordProd_shuffleBlockWord ω hprod)
  -- The map sends each product basis vector to the corresponding quiver Hecke basis vector.
  have h : shuffleConcatMap P ω = (B.equiv big shuffleBasisIndexEquiv).toLinearMap := by
    refine B.ext fun ⟨u, x, x'⟩ ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, shuffleBasisIndexEquiv_apply,
      basisOfReducedWords_apply, Pi.basis_apply, shuffleConcatMap_single]
    simp only [Module.Basis.tensorProduct_apply, bn, bm,
      basisOfReducedWords_apply, concat_tmul_psi_mul_monomial_mul_e,
      minimalCosetRepProdFinSumPermEquiv_apply, shuffleBlockWord_mul_finSumPerm]
    simp only [List.map_append, List.prod_append, mul_assoc]
  rw [h]
  exact (B.equiv big shuffleBasisIndexEquiv).bijective

variable (P) in
/-- **The quiver Hecke algebra `Rₙ₊ₘ` is free as a right `Rₙ ⊗ Rₘ`-module on the shuffle
crossings.** For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the
`k`-linear equivalence `x ↦ ∑_u ψ_(ω u) ι(x_u)` from families indexed by the shuffles. It is
right linear over `Rₙ ⊗ Rₘ` acting through `ι`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv_symm_mul_concat`). -/
def shuffleConcatEquiv (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ≃ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  LinearEquiv.ofBijective (shuffleConcatMap P ω) (shuffleConcatMap_bijective ω hω hprod)

@[simp]
theorem shuffleConcatEquiv_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatEquiv P ω hω hprod x = shuffleConcatMap P ω x :=
  LinearEquiv.ofBijective_apply _ _

/-- The coordinates of `z ι(c)` over the shuffle crossings are those of `z` multiplied on the
right by `c`. It is a `simp↓` lemma so that it fires before `concat_tmul` rewrites `ι(c)` for a
pure tensor `c`. -/
@[simp↓]
theorem shuffleConcatEquiv_symm_mul_concat
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m))
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    (shuffleConcatEquiv P ω hω hprod).symm (z * concat P n m c) =
      fun u ↦ (shuffleConcatEquiv P ω hω hprod).symm z u * c := by
  rw [LinearEquiv.symm_apply_eq, shuffleConcatEquiv_apply, shuffleConcatMap_mul_concat,
    ← shuffleConcatEquiv_apply ω hω hprod, LinearEquiv.apply_symm_apply]

/-- The coordinates of `ψ_(ω u) ι(x)` over the shuffle crossings are `x` at `u` and zero
elsewhere. It is a high-priority `simp↓` lemma so that it fires before the more general
`shuffleConcatEquiv_symm_mul_concat` and before `concat_tmul` rewrites `ι(x)` for a pure tensor
`x`. -/
@[simp↓ high]
theorem shuffleConcatEquiv_symm_psi_mul_concat
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    (shuffleConcatEquiv P ω hω hprod).symm (((ω u).map psi).prod * concat P n m x) =
      Pi.single u x := by
  rw [LinearEquiv.symm_apply_eq, shuffleConcatEquiv_apply, shuffleConcatMap_single]

/-- The coordinates of the shuffle crossing `ψ_(ω u)` itself are `1` at `u` and zero
elsewhere. -/
@[simp]
theorem shuffleConcatEquiv_symm_psi
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (shuffleConcatEquiv P ω hω hprod).symm ((ω u).map psi).prod = Pi.single u 1 := by
  simpa only [map_one, mul_one] using shuffleConcatEquiv_symm_psi_mul_concat ω hω hprod u 1

/-- **Concatenation `Rₙ ⊗ Rₘ → Rₙ₊ₘ` is injective.** -/
theorem concat_injective (P : Parameters A k) (n m : ℕ) : Function.Injective (concat P n m) := by
  classical
  have hone := (permCoxeterSystem (n + m)).isMinimalCosetRep_one (blockParabolicSet n m)
  let ω := (permCoxeterSystem (n + m)).reducedWord
  have hω (u) (_ : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u) :=
    (permCoxeterSystem (n + m)).isReduced_reducedWord u
  have hprod (u) (_ : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u) :=
    (permCoxeterSystem (n + m)).wordProd_reducedWord u
  intro s t hst
  have h (x) : (shuffleConcatEquiv P ω hω hprod).symm (concat P n m x) = Pi.single ⟨1, hone⟩ x := by
    simpa only [ω, CoxeterSystem.reducedWord_one, List.map_nil, List.prod_nil, one_mul] using
      shuffleConcatEquiv_symm_psi_mul_concat (P := P) ω hω hprod ⟨1, hone⟩ x
  exact Pi.single_injective (Subtype.mk 1 hone) ((h s).symm.trans ((congrArg _ hst).trans (h t)))

/-- Lift diagonal weights to the tensor product by splitting each sequence idempotent
at the block boundary. -/
def splitDiagonal (P : Parameters A k) {n m : ℕ} :
    ((Fin (n + m) → I) → k) →ₐ[k] QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m := by
  let p (i : Fin (n + m) → I) : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m :=
    e (i ∘ Fin.castAdd m) ⊗ₜ[k] e (i ∘ Fin.natAdd n)
  have hp : CompleteOrthogonalIdempotents p := by
    apply (CompleteOrthogonalIdempotents.map_injective_iff (concat P n m).toRingHom
      (concat_injective P n m)).mp
    have h : (concat P n m).toRingHom ∘ p = e := by
      funext i
      exact concat_e_comp_castAdd_tmul_e_comp_natAdd i
    rw [h]
    exact completeOrthogonalIdempotents_e
  exact hp.linearCombinationAlgHom

/-- Each summand of the split diagonal uses the idempotents of the two blocks of its sequence. -/
theorem splitDiagonal_def {n m : ℕ} (f : (Fin (n + m) → I) → k) :
    splitDiagonal P f = ∑ i, f i • (e (i ∘ Fin.castAdd m) ⊗ₜ[k] e (i ∘ Fin.natAdd n)) :=
  CompleteOrthogonalIdempotents.linearCombinationAlgHom_apply _ _

/-- The split diagonal is additive in its weights. -/
theorem splitDiagonal_add {n m : ℕ} (f g : (Fin (n + m) → I) → k) :
    splitDiagonal P (f + g) = splitDiagonal P f + splitDiagonal P g :=
  map_add (splitDiagonal P) f g

/-- The split diagonal commutes with scalar multiplication of its weights. -/
theorem splitDiagonal_smul {n m : ℕ} (c : k) (f : (Fin (n + m) → I) → k) :
    splitDiagonal P (c • f) = c • splitDiagonal P f :=
  map_smul (splitDiagonal P) c f

/-- Concatenation sends the split diagonal to the diagonal in the full algebra. -/
@[simp]
theorem concat_splitDiagonal {n m : ℕ} (f : (Fin (n + m) → I) → k) :
    concat P n m (splitDiagonal P f) = diagonal f := by
  simp only [splitDiagonal_def, map_sum, map_smul, concat_e_comp_castAdd_tmul_e_comp_natAdd,
    diagonal_def]

/-- The constant-one function gives the unit of the coefficient algebra. -/
@[simp]
theorem splitDiagonal_one : splitDiagonal P (n := n) (m := m) 1 = 1 :=
  map_one (splitDiagonal P)

/-- Multiplication of split diagonals corresponds to pointwise multiplication. -/
theorem splitDiagonal_mul_splitDiagonal (f g : (Fin (n + m) → I) → k) :
    splitDiagonal P f * splitDiagonal P g = splitDiagonal P (f * g) :=
  (map_mul (splitDiagonal P) f g).symm

section DiagonalCoordinates

variable (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
  (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).IsReduced (ω u))
  (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).wordProd (ω u) = u)

local notation "S" => {u // CoxeterSystem.IsMinimalCosetRep
  (permCoxeterSystem (n + m)) (blockParabolicSet n m) u}
local notation "E" => shuffleConcatEquiv P ω hω hprod

/-- In each shuffle coordinate, left multiplication by a diagonal element reads the colours
at the inverse images of its strand positions. -/
@[simp↓]
theorem shuffleConcatEquiv_symm_diagonal_mul
    (f : (Fin (n + m) → I) → k) (z : QuiverHeckeAlgebra P (n + m)) (u : S) :
    (E).symm (diagonal f * z) u =
      splitDiagonal P (fun i ↦ f (i ∘ u.val.symm)) * (E).symm z u := by
  have hmove (v : S) :
      diagonal f * ((ω v).map psi).prod =
        ((ω v).map psi).prod * concat P n m (splitDiagonal P (fun i ↦ f (i ∘ v.val.symm))) := by
    simp only [diagonal_mul_psi_prod, prod_map_adjacent_swap, hprod v v.prop,
      concat_splitDiagonal, Equiv.Perm.inv_def]
  have h : E (fun v ↦ splitDiagonal P (fun i ↦ f (i ∘ v.val.symm)) * (E).symm z v) =
      diagonal f * z := by
    conv_rhs => rw [← (E).apply_symm_apply z, shuffleConcatEquiv_apply, shuffleConcatMap_apply]
    simp only [shuffleConcatEquiv_apply, shuffleConcatMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, hmove, mul_assoc, map_mul]
  rw [← h, LinearEquiv.symm_apply_apply]

end DiagonalCoordinates

open scoped Classical in
/-- **Unique expansion over the shuffle crossings.** For any choice of reduced expressions `ω u`
of the `(n, m)`-shuffles `u`, every element of `Rₙ₊ₘ` is uniquely a sum `∑_u ψ_(ω u) ι(x_u)` with
`x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem existsUnique_sum_psi_mul_concat_eq
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃! x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) = z := by
  simpa only [shuffleConcatMap_apply] using
    (shuffleConcatMap_bijective (P := P) ω hω hprod).existsUnique z

/-- **The quiver Hecke algebra is free as a left module over a concatenation.** For any choice
of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the map `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)`
is bijective. It is the horizontal reflection of `shuffleConcatMap_bijective`. -/
theorem concatShuffleMap_bijective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Bijective (concatShuffleMap P ω) := by
  refine (Function.Bijective.of_comp_iff'
    (MulOpposite.unop_bijective.comp (reverseOpEquiv P (n + m)).bijective) _).mp ?_
  have h : (MulOpposite.unop ∘ reverseOpEquiv P (n + m)) ∘ concatShuffleMap P ω =
      shuffleConcatMap P ω ∘ (tensorReverse P n m ∘ ·) :=
    funext (unop_reverseOpEquiv_concatShuffleMap ω)
  rw [h]
  exact (shuffleConcatMap_bijective ω hω hprod).comp (tensorReverse P n m).bijective.comp_left

variable (P) in
/-- **The quiver Hecke algebra `Rₙ₊ₘ` is free as a left `Rₙ ⊗ Rₘ`-module on the reversed shuffle
crossings.** For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the
`k`-linear equivalence `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)` from families indexed by the shuffles. It is
left linear over `Rₙ ⊗ Rₘ` acting through `ι`
(`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleEquiv_symm_concat_mul`); the corresponding basis is
`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis`. -/
def concatShuffleEquiv (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ≃ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  (LinearEquiv.piCongrRight fun _ ↦ tensorReverse P n m).trans
    ((shuffleConcatEquiv P ω hω hprod).trans
      ((reverseOpEquiv P (n + m)).toLinearEquiv.trans
        (MulOpposite.opLinearEquiv k).symm))

@[simp]
theorem concatShuffleEquiv_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleEquiv P ω hω hprod x = concatShuffleMap P ω x := by
  apply MulOpposite.unop_injective.comp (reverseOpEquiv P (n + m)).injective
  simp [concatShuffleEquiv]

/-- The coordinates of `ι(c) z` over the reversed shuffle crossings are those of `z` multiplied
on the left by `c`. It is a `simp↓` lemma so that it fires before `concat_tmul` rewrites `ι(c)`
for a pure tensor `c`. -/
@[simp↓]
theorem concatShuffleEquiv_symm_concat_mul
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (z : QuiverHeckeAlgebra P (n + m)) :
    (concatShuffleEquiv P ω hω hprod).symm (concat P n m c * z) =
      fun u ↦ c * (concatShuffleEquiv P ω hω hprod).symm z u := by
  rw [LinearEquiv.symm_apply_eq, concatShuffleEquiv_apply, concat_mul_concatShuffleMap,
    ← concatShuffleEquiv_apply ω hω hprod, LinearEquiv.apply_symm_apply]

/-- The coordinates of `ι(x) ψ_((ω u)ʳᵉᵛ)` over the reversed shuffle crossings are `x` at `u`
and zero elsewhere. It is a high-priority `simp↓` lemma so that it fires before the more general
`concatShuffleEquiv_symm_concat_mul` and before `concat_tmul` rewrites `ι(x)` for a pure tensor
`x`. -/
@[simp↓ high]
theorem concatShuffleEquiv_symm_concat_mul_psi
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    (concatShuffleEquiv P ω hω hprod).symm (concat P n m x * ((ω u).map psi).reverse.prod) =
      Pi.single u x := by
  rw [LinearEquiv.symm_apply_eq, concatShuffleEquiv_apply, concatShuffleMap_single]

/-- The coordinates of the reversed shuffle crossing `ψ_((ω u)ʳᵉᵛ)` itself are `1` at `u` and
zero elsewhere. -/
@[simp]
theorem concatShuffleEquiv_symm_psi
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (concatShuffleEquiv P ω hω hprod).symm ((ω u).map psi).reverse.prod = Pi.single u 1 := by
  simpa only [map_one, one_mul] using concatShuffleEquiv_symm_concat_mul_psi ω hω hprod u 1

open scoped Classical in
/-- **Unique expansion over the reversed shuffle crossings.** For any choice of reduced
expressions `ω u` of the `(n, m)`-shuffles `u`, every element of `Rₙ₊ₘ` is uniquely a sum
`∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)` with `x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem existsUnique_sum_concat_mul_psi_eq
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃! x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        concat P n m (x u) * ((ω u).map psi).reverse.prod = z := by
  simpa only [concatShuffleMap_apply] using
    (concatShuffleMap_bijective (P := P) ω hω hprod).existsUnique z

variable (P) in
/-- **The reversed shuffle crossings form a basis of `Rₙ₊ₘ` as a left `Rₙ ⊗ Rₘ`-module**, acting
through concatenation, for any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`
(`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis_apply`). Its coordinate map is the inverse
of `TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleEquiv`. -/
def concatShuffleBasis (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    letI := (concat P n m).toRingHom.toModule
    Module.Basis {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) (QuiverHeckeAlgebra P (n + m)) :=
  letI := (concat P n m).toRingHom.toModule
  Module.Basis.ofEquivFun
    { (concatShuffleEquiv P ω hω hprod).symm with
      map_smul' := fun c z ↦ by
        ext u
        simp [RingHom.toModule_smul] }

/-- The shuffle basis coordinates are the inverse shuffle equivalence. -/
@[simp]
theorem concatShuffleBasis_repr_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m))
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    letI := (concat P n m).toRingHom.toModule
    (concatShuffleBasis P ω hω hprod).repr z u = (concatShuffleEquiv P ω hω hprod).symm z u := by
  let := (concat P n m).toRingHom.toModule
  exact Module.Basis.ofEquivFun_repr_apply _ z u

/-- The basis vector of `concatShuffleBasis` at a shuffle `u` is the reversed crossing
`ψ_((ω u)ʳᵉᵛ)`. -/
@[simp]
theorem concatShuffleBasis_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    letI := (concat P n m).toRingHom.toModule
    concatShuffleBasis P ω hω hprod u = ((ω u).map psi).reverse.prod := by
  let := (concat P n m).toRingHom.toModule
  apply Module.Basis.apply_eq_iff.mpr
  ext v
  rw [concatShuffleBasis_repr_apply, concatShuffleEquiv_symm_psi]
  simp only [Pi.single_apply, Finsupp.single_apply]

variable (P n m) in
/-- **`Rₙ₊ₘ` is a free left `Rₙ ⊗ Rₘ`-module**, acting through concatenation, with basis the
reversed shuffle crossings (`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis`). -/
theorem free_concat :
    letI := (concat P n m).toRingHom.toModule
    Module.Free (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) :=
  letI := (concat P n m).toRingHom.toModule
  Module.Free.of_basis (concatShuffleBasis P (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u))

variable (P n m) in
/-- `Rₙ₊ₘ` is a finitely generated left `Rₙ ⊗ Rₘ`-module, acting through concatenation: it is
generated by the finitely many reversed shuffle crossings. -/
theorem finite_concat :
    letI := (concat P n m).toRingHom.toModule
    Module.Finite (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) :=
  letI := (concat P n m).toRingHom.toModule
  Module.Finite.of_basis (concatShuffleBasis P (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u))
end QuiverHeckeAlgebra

end TauCeti.KLR
