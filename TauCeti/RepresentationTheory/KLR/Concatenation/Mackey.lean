/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Corners in shuffle coordinates

For any block sizes, left multiplication by a diagonal element permutes its colour
sequence separately in each shuffle coordinate. Cutting on the right by a concatenated
element uses the same right factor in every coordinate. Together these formulas identify
a two-sided corner with a product of corners in the tensor-product algebra.

In the shuffle basis for `Rₙ₊₁` over `Rₙ ⊗ R₁`, cutting by a last-colour idempotent
on the left tests the colour at the preimage of the last strand under the shuffle.
Cutting on the right tests the original last strand. This identifies the entire corner
with a product of corners in the tensor-product algebra, for any choice of reduced words.
The identity shuffle can only contribute when the two last colours agree. These results
hold for finite colour sets over any commutative coefficient ring, with arbitrary parameters.

These coordinates describe the two cases of the singleton Mackey comparison used in
Kang–Kashiwara, *Categorification of highest weight modules via Khovanov–Lauda–Rouquier
algebras*, §5. The underlying shuffle basis is the right-module form of Khovanov–Lauda,
*A diagrammatic approach to categorification of quantum groups I*, Proposition 2.16.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

section DiagonalCoordinates

variable {n m : ℕ}
  (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
  (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).IsReduced (ω u))
  (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).wordProd (ω u) = u)

local notation "S" => {u // CoxeterSystem.IsMinimalCosetRep
  (permCoxeterSystem (n + m)) (blockParabolicSet n m) u}
local notation "E" => shuffleConcatEquiv P ω hω hprod

/-- A corner with diagonal left factor and concatenated right factor identifies with the product
of the corresponding coefficient corners. The factors need not be idempotents. -/
def diagonalCornerShuffleEquiv (f : (Fin (n + m) → I) → k)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    cornerSubmodule k (diagonal f) (concat P n m c) ≃ₗ[k]
      ∀ u : S, cornerSubmodule k (splitDiagonal P (fun i ↦ f (i ∘ u.val.symm))) c := by
  let cut (u : S) := LinearMap.mulLeftRight k (splitDiagonal P (fun i ↦ f (i ∘ u.val.symm)), c)
  have hcomp :
      (E).symm.toLinearMap.comp (LinearMap.mulLeftRight k (diagonal f, concat P n m c)) =
        (LinearMap.piMap cut).comp (E).symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_piMap,
      Pi.map_apply, cut, LinearMap.mulLeftRight_apply, shuffleConcatEquiv_symm_mul_concat,
      shuffleConcatEquiv_symm_diagonal_mul]
  have h :
      (cornerSubmodule k (diagonal f) (concat P n m c)).map (E).symm.toLinearMap =
        Submodule.pi Set.univ (fun u ↦
          cornerSubmodule k (splitDiagonal P (fun i ↦ f (i ∘ u.val.symm))) c) := by
    rw [cornerSubmodule_def, LinearMap.map_range_eq_range_of_comp_eq _ (E).symm.surjective
      hcomp.symm, LinearMap.range_piMap]
    simp only [cut, cornerSubmodule_def]
  exact ((E).symm.ofSubmodules _ _ h).trans (Submodule.piEquiv _)

@[simp]
theorem coe_diagonalCornerShuffleEquiv_apply (f : (Fin (n + m) → I) → k)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (z : cornerSubmodule k (diagonal f) (concat P n m c)) (u : S) :
    (diagonalCornerShuffleEquiv ω hω hprod f c z u :
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) = (E).symm z u := by
  simp [diagonalCornerShuffleEquiv]

@[simp]
theorem coe_diagonalCornerShuffleEquiv_symm_apply (f : (Fin (n + m) → I) → k)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (x : ∀ u : S, cornerSubmodule k (splitDiagonal P (fun i ↦ f (i ∘ u.val.symm))) c) :
    ((diagonalCornerShuffleEquiv ω hω hprod f c).symm x : QuiverHeckeAlgebra P (n + m)) =
      E (fun u ↦ x u) := by
  simp [diagonalCornerShuffleEquiv]

end DiagonalCoordinates

/-- The projector onto colour `i` at strand `r`, in the coefficient algebra for
the `(n, 1)` shuffle expansion. -/
def singletonShuffleColorIdempotent (P : Parameters A k) {n : ℕ} (r : Fin (n + 1)) (i : I) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1 :=
  r.lastCases (1 ⊗ₜ[k] e (fun _ ↦ i)) fun s ↦
    blockMap P s 1 n (by omega) (e fun _ ↦ i) ⊗ₜ[k] 1

@[simp]
theorem singletonShuffleColorIdempotent_last {n : ℕ} (i : I) :
    singletonShuffleColorIdempotent P (Fin.last n) i = 1 ⊗ₜ[k] e (fun _ ↦ i) := by
  simp [singletonShuffleColorIdempotent]

@[simp]
theorem singletonShuffleColorIdempotent_castSucc {n : ℕ} (r : Fin n) (i : I) :
    singletonShuffleColorIdempotent P r.castSucc i =
      blockMap P r 1 n (by omega) (e fun _ ↦ i) ⊗ₜ[k] 1 := by
  simp [singletonShuffleColorIdempotent]

/-- Concatenation sends the coefficient projector to the same strand-colour projector in
the full algebra. -/
@[simp]
theorem concat_singletonShuffleColorIdempotent {n : ℕ} (r : Fin (n + 1)) (i : I) :
    concat P n 1 (singletonShuffleColorIdempotent P r i) =
      blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) := by
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · simp [Fin.val_last]
  · simp only [singletonShuffleColorIdempotent_castSucc, concat_tmul, map_one, mul_one]
    simp only [blockMap_blockMap, zero_add, Fin.val_castSucc]

/-- The coefficient projectors at a fixed strand are orthogonal idempotents. -/
@[simp]
theorem singletonShuffleColorIdempotent_mul_singletonShuffleColorIdempotent {n : ℕ}
    (r : Fin (n + 1)) (i j : I) :
    singletonShuffleColorIdempotent P r i * singletonShuffleColorIdempotent P r j =
      if i = j then singletonShuffleColorIdempotent P r i else 0 := by
  apply concat_injective P n 1
  rw [map_mul, concat_singletonShuffleColorIdempotent, concat_singletonShuffleColorIdempotent,
    ← map_mul, e_const_mul_e_const, apply_ite (concat P n 1),
    concat_singletonShuffleColorIdempotent, map_zero,
    apply_ite (blockMap P r 1 (n + 1) (by omega)), map_zero]

/-- The strand-colour selector in shuffle coefficients is idempotent. -/
theorem isIdempotentElem_singletonShuffleColorIdempotent {n : ℕ} (r : Fin (n + 1)) (i : I) :
    IsIdempotentElem (singletonShuffleColorIdempotent P r i) :=
  (singletonShuffleColorIdempotent_mul_singletonShuffleColorIdempotent r i i).trans
    (ite_eq_left rfl)

/-- At a fixed strand the coefficient projectors sum to the unit. -/
theorem sum_singletonShuffleColorIdempotent {n : ℕ} (r : Fin (n + 1)) :
    ∑ i, singletonShuffleColorIdempotent P r i = 1 := by
  apply concat_injective P n 1
  simp only [map_sum, map_one, concat_singletonShuffleColorIdempotent]
  rw [← map_sum, sum_e_const, map_one]

/-- The last coefficient projector concatenates to the last-colour idempotent. -/
theorem concat_singletonShuffleColorIdempotent_last {n : ℕ} (i : I) :
    concat P n 1 (singletonShuffleColorIdempotent P (Fin.last n) i) =
      lastColorIdempotent P n i :=
  (concat_singletonShuffleColorIdempotent (Fin.last n) i).trans (lastColorIdempotent_def P n i).symm

/-- The split diagonal indicator at a single strand is its coefficient projector. -/
theorem splitDiagonal_ite_eq_singletonShuffleColorIdempotent {n : ℕ} (r : Fin (n + 1)) (i : I) :
    splitDiagonal P (n := n) (m := 1) (fun j ↦ if j r = i then 1 else 0) =
      singletonShuffleColorIdempotent P r i := by
  apply concat_injective
  rw [concat_splitDiagonal, concat_singletonShuffleColorIdempotent,
    blockMap_e_const_eq_diagonal]

section Coordinates

variable {n : ℕ}
  (ω : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1 - 1)))
  (hω : ∀ u, (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) u →
    (permCoxeterSystem (n + 1)).IsReduced (ω u))
  (hprod : ∀ u, (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) u →
    (permCoxeterSystem (n + 1)).wordProd (ω u) = u)

local notation "S" => {u // CoxeterSystem.IsMinimalCosetRep
  (permCoxeterSystem (n + 1)) (blockParabolicSet n 1) u}
local notation "E" => shuffleConcatEquiv P ω hω hprod
local notation "p" => singletonShuffleColorIdempotent P

/-- Left multiplication by a colour projector in shuffle coordinates reads the source
strand that the shuffle sends to the indicated target strand. -/
@[simp↓]
theorem shuffleConcatEquiv_symm_blockMap_e_mul
    (r : Fin (n + 1)) (i : I) (z : QuiverHeckeAlgebra P (n + 1)) (u : S) :
    (E).symm (blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) * z) u =
      p (u.val.symm r) i * (E).symm z u := by
  rw [blockMap_e_const_eq_diagonal, shuffleConcatEquiv_symm_diagonal_mul]
  exact congrArg (· * (E).symm z u) (splitDiagonal_ite_eq_singletonShuffleColorIdempotent _ _)

/-- Left and right multiplication by last-colour projectors restrict each shuffle coordinate
to its corresponding corner of `Rₙ ⊗ R₁`. -/
@[simp↓]
theorem shuffleConcatEquiv_symm_lastColorIdempotent_mul_mul_lastColorIdempotent
    (i j : I) (z : QuiverHeckeAlgebra P (n + 1)) (u : S) :
    (E).symm (lastColorIdempotent P n i * z *
      lastColorIdempotent P n j) u =
      p (u.val.symm (Fin.last n)) i * (E).symm z u * p (Fin.last n) j := by
  rw [← concat_singletonShuffleColorIdempotent_last (P := P) j,
    shuffleConcatEquiv_symm_mul_concat, lastColorIdempotent_def]
  exact congrArg (· * p (Fin.last n) j)
    (shuffleConcatEquiv_symm_blockMap_e_mul ω hω hprod (Fin.last n) i z u)

/-- The two-sided last-colour corner is the product of the coefficient corners over the
shuffles. In the coordinate at `u`, the left projector tests the colour at `u⁻¹(n)`,
and the right projector tests the colour at `n`, with zero-based strand indices. -/
def lastColorCornerShuffleEquiv (i j : I) :
    cornerSubmodule k (lastColorIdempotent P n i)
      (lastColorIdempotent P n j) ≃ₗ[k]
        (∀ u : S, cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)) := by
  let f : (Fin (n + 1) → I) → k := fun l ↦ if l (Fin.last n) = i then 1 else 0
  exact (LinearEquiv.ofEq _ _ (congrArg₂ (cornerSubmodule k)
    (lastColorIdempotent_eq_diagonal P n i)
    (concat_singletonShuffleColorIdempotent_last (P := P) j).symm)).trans
    ((diagonalCornerShuffleEquiv ω hω hprod f (p (Fin.last n) j)).trans
      (LinearEquiv.piCongrRight fun u ↦ LinearEquiv.ofEq _ _
        (congrArg (fun a ↦ cornerSubmodule k a (p (Fin.last n) j))
          (splitDiagonal_ite_eq_singletonShuffleColorIdempotent (u.val.symm (Fin.last n)) i))))

@[simp]
theorem coe_lastColorCornerShuffleEquiv_apply (i j : I)
    (z : cornerSubmodule k (lastColorIdempotent P n i)
      (lastColorIdempotent P n j)) (u : S) :
    (lastColorCornerShuffleEquiv (P := P) ω hω hprod i j z u :
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) = (E).symm z u := by
  simp only [lastColorCornerShuffleEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.coe_ofEq_apply]
  rw [coe_diagonalCornerShuffleEquiv_apply, LinearEquiv.coe_ofEq_apply]

@[simp]
theorem coe_lastColorCornerShuffleEquiv_symm_apply (i j : I)
    (f : ∀ u : S, cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)) :
    ((lastColorCornerShuffleEquiv (P := P) ω hω hprod i j).symm f :
      QuiverHeckeAlgebra P (n + 1)) = E (fun u ↦ f u) := by
  simp only [lastColorCornerShuffleEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  rw [coe_diagonalCornerShuffleEquiv_symm_apply]
  simp only [LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

private theorem lastColorCorner_eq_zero {i j : I} (hij : i ≠ j)
    (u : S) (hu : u.val (Fin.last n) = Fin.last n)
    (x : cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)) : x = 0 := by
  rw [← Submodule.coe_eq_zero]
  have hfix : u.val.symm (Fin.last n) = Fin.last n := u.val.symm_apply_eq.mpr hu.symm
  have hx := x.prop
  simp only [cornerSubmodule_def, LinearMap.mem_range] at hx
  obtain ⟨y, hy⟩ := hx
  rw [← hy, LinearMap.mulLeftRight_apply, hfix]
  apply concat_injective (P := P) n 1
  simp only [map_zero, map_mul, concat_singletonShuffleColorIdempotent_last]
  rw [(commute_lastColorIdempotent_of_mem_range_concat i (AlgHom.mem_range_self _ y)).eq,
    mul_assoc, lastColorIdempotent_mul_lastColorIdempotent, ite_eq_right hij, mul_zero]

/-- For distinct last colours, every shuffle fixing the last strand has zero coordinate
in the corner. In particular the identity shuffle contributes only for equal colours. -/
theorem shuffleConcatEquiv_symm_eq_zero_of_lastColor_ne {i j : I} (hij : i ≠ j)
    {z : QuiverHeckeAlgebra P (n + 1)}
    (hz : z ∈ cornerSubmodule k (lastColorIdempotent P n i) (lastColorIdempotent P n j))
    (u : S) (hu : u.val (Fin.last n) = Fin.last n) :
    (E).symm z u = 0 := by
  simpa only [coe_lastColorCornerShuffleEquiv_apply, ZeroMemClass.coe_zero] using
    congrArg Subtype.val (lastColorCorner_eq_zero hij u hu
      (lastColorCornerShuffleEquiv ω hω hprod i j ⟨z, hz⟩ u))

/-- Between distinct last colours the corner is parametrized by exactly the shuffles that
move the last strand. A family of coefficient-corner elements on these shuffles extends
by zero to the full shuffle expansion. -/
def lastColorCornerShuffleEquivOfNe {i j : I} (hij : i ≠ j) :
    cornerSubmodule k (lastColorIdempotent P n i)
      (lastColorIdempotent P n j) ≃ₗ[k]
        (∀ u : {u : S // u.val (Fin.last n) ≠ Fin.last n},
          cornerSubmodule k (p (u.val.val.symm (Fin.last n)) i) (p (Fin.last n) j)) := by
  let F (u : S) := cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)
  letI (u : {u : S // ¬ u.val (Fin.last n) ≠ Fin.last n}) : Unique (F u) :=
    { default := 0
      uniq := lastColorCorner_eq_zero hij u.val (not_ne_iff.mp u.prop) }
  exact (lastColorCornerShuffleEquiv ω hω hprod i j).trans
    ((LinearEquiv.piEquivPiSubtypeProd k (fun u : S ↦ u.val (Fin.last n) ≠ Fin.last n)
      (fun u ↦ ↥(F u))).trans LinearEquiv.prodUnique)

@[simp]
theorem coe_lastColorCornerShuffleEquivOfNe_apply {i j : I} (hij : i ≠ j)
    (z : cornerSubmodule k (lastColorIdempotent P n i)
      (lastColorIdempotent P n j))
    (u : {u : S // u.val (Fin.last n) ≠ Fin.last n}) :
    (lastColorCornerShuffleEquivOfNe (P := P) ω hω hprod hij z u :
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) = (E).symm z u.val := by
  simp only [lastColorCornerShuffleEquivOfNe, LinearEquiv.trans_apply,
    LinearEquiv.prodUnique_apply, LinearEquiv.piEquivPiSubtypeProd_apply]
  rw [coe_lastColorCornerShuffleEquiv_apply]

/-- The inverse for distinct last colours uses the shuffle expansion of the zero-extended
family. -/
@[simp]
theorem coe_lastColorCornerShuffleEquivOfNe_symm_apply {i j : I} (hij : i ≠ j)
    (f : ∀ u : {u : S // u.val (Fin.last n) ≠ Fin.last n},
      cornerSubmodule k (p (u.val.val.symm (Fin.last n)) i) (p (Fin.last n) j)) :
    ((lastColorCornerShuffleEquivOfNe (P := P) ω hω hprod hij).symm f :
      QuiverHeckeAlgebra P (n + 1)) =
      (E) (fun u ↦ if hu : u.val (Fin.last n) ≠ Fin.last n then ↑(f ⟨u, hu⟩) else 0) := by
  simp only [lastColorCornerShuffleEquivOfNe, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    coe_lastColorCornerShuffleEquiv_symm_apply]
  congr 1
  funext u
  rw [LinearEquiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with hu
  · -- The first component of `LinearEquiv.prodUnique.symm f` is definitionally `f`.
    rfl
  · exact congrArg Subtype.val (lastColorCorner_eq_zero hij u (not_ne_iff.mp hu) _)

end Coordinates

end TauCeti.KLR.QuiverHeckeAlgebra
