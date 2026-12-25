/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RepresentationTheory.KLR.OneStrand

/-!
# Last-colour corners in singleton shuffle coordinates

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

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-- The projector onto colour `i` at strand `r`, in the coefficient algebra for
the `(n, 1)` shuffle expansion. -/
def singletonShuffleColourIdempotent (P : Parameters A k) {n : ℕ} (r : Fin (n + 1)) (i : I) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1 :=
  r.lastCases (1 ⊗ₜ[k] e (fun _ ↦ i)) fun s ↦
    blockMap P s 1 n (by omega) (e fun _ ↦ i) ⊗ₜ[k] 1

@[simp]
theorem singletonShuffleColourIdempotent_last {n : ℕ} (i : I) :
    singletonShuffleColourIdempotent P (Fin.last n) i = 1 ⊗ₜ[k] e (fun _ ↦ i) := by
  simp [singletonShuffleColourIdempotent]

@[simp]
theorem singletonShuffleColourIdempotent_castSucc {n : ℕ} (r : Fin n) (i : I) :
    singletonShuffleColourIdempotent P r.castSucc i =
      blockMap P r 1 n (by omega) (e fun _ ↦ i) ⊗ₜ[k] 1 := by
  simp [singletonShuffleColourIdempotent]

/-- The strand-colour selector in shuffle coefficients is idempotent. -/
theorem isIdempotentElem_singletonShuffleColourIdempotent {n : ℕ} (r : Fin (n + 1)) (i : I) :
    IsIdempotentElem (singletonShuffleColourIdempotent P r i) := by
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · simp [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]
  · simp [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, e_mul_e]

private theorem blockMap_singleColour_eq_diagonal {n : ℕ} (r : Fin n) (i : I) :
    blockMap P r 1 n (by omega) (e fun _ ↦ i) =
      diagonal (fun j ↦ if j r = i then 1 else 0) := by
  rw [blockMap_e, diagonal_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ite_smul, funext_iff]

/-- Concatenation sends the coefficient projector to the same strand-colour projector in
the full algebra. -/
@[simp]
theorem concat_singletonShuffleColourIdempotent {n : ℕ} (r : Fin (n + 1)) (i : I) :
    concat P n 1 (singletonShuffleColourIdempotent P r i) =
      blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) := by
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · simp [Fin.val_last]
  · simp only [singletonShuffleColourIdempotent_castSucc, concat_tmul, map_one, mul_one]
    simp only [blockMap_blockMap, zero_add, Fin.val_castSucc]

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
local notation "p" => singletonShuffleColourIdempotent P

/-- Left multiplication by a colour projector in shuffle coordinates reads the source
strand that the shuffle sends to the indicated target strand. -/
theorem shuffleConcatEquiv_symm_blockMap_singleColour_mul
    (r : Fin (n + 1)) (i : I) (z : QuiverHeckeAlgebra P (n + 1)) (u : S) :
    (E).symm (blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) * z) u =
      p (u.val.symm r) i * (E).symm z u := by
  have hmove (v : S) :
      blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) * ((ω v).map psi).prod =
        ((ω v).map psi).prod * concat P n 1 (p (v.val.symm r) i) := by
    have hword : ((ω v).map fun s : Fin (n + 1 - 1) =>
        Equiv.swap (⟨s, by omega⟩ : Fin (n + 1)) ⟨s + 1, by omega⟩).prod = v.val := by
      have heq : (fun s : Fin (n + 1 - 1) =>
          Equiv.swap (⟨s, by omega⟩ : Fin (n + 1)) ⟨s + 1, by omega⟩) =
          transposition := by
        funext s
        rw [transposition_eq_swap, show strand s = ⟨s, by omega⟩ from Fin.ext (val_strand s),
          show strandSucc s = ⟨s + 1, by omega⟩ from Fin.ext (val_strandSucc s)]
      rw [heq, ← permCoxeterSystem_wordProd]
      exact hprod v v.prop
    simp only [concat_singletonShuffleColourIdempotent, blockMap_singleColour_eq_diagonal,
      diagonal_mul_psi_prod, hword, Function.comp_apply, Equiv.Perm.inv_def]
  have h : E (fun v ↦ p (v.val.symm r) i * (E).symm z v) =
      blockMap P r 1 (n + 1) (by omega) (e fun _ ↦ i) * z := by
    conv_rhs => rw [← (E).apply_symm_apply z, shuffleConcatEquiv_apply, shuffleConcatMap_apply]
    simp only [shuffleConcatEquiv_apply, shuffleConcatMap_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_assoc, hmove, mul_assoc, map_mul]
  rw [← h, LinearEquiv.symm_apply_apply]

/-- Left and right multiplication by last-colour projectors restrict each shuffle coordinate
to its corresponding corner of `Rₙ ⊗ R₁`. -/
theorem shuffleConcatEquiv_symm_lastColour_mul_mul
    (i j : I) (z : QuiverHeckeAlgebra P (n + 1)) (u : S) :
    (E).symm (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * z *
      blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) u =
      p (u.val.symm (Fin.last n)) i * (E).symm z u * p (Fin.last n) j := by
  have hr : blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) =
      concat P n 1 (p (Fin.last n) j) :=
    (concat_singletonShuffleColourIdempotent (P := P) (Fin.last n) j).symm
  rw [hr, shuffleConcatEquiv_symm_mul_concat]
  exact congrArg (· * p (Fin.last n) j)
    (shuffleConcatEquiv_symm_blockMap_singleColour_mul ω hω hprod (Fin.last n) i z u)

/-- The two-sided last-colour corner is the product of the coefficient corners over the
shuffles. In the coordinate at `u`, the left projector tests the colour at `u⁻¹(n)`,
and the right projector tests the colour at `n`, with zero-based strand indices. -/
def lastColourCornerShuffleEquiv (i j : I) :
    cornerSubmodule k (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i))
      (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) ≃ₗ[k]
        (∀ u : S, cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)) := by
  let ei := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)
  let ej := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)
  have hi : IsIdempotentElem ei := (isIdempotentElem_e P 1 _).map _
  have hj : IsIdempotentElem ej := (isIdempotentElem_e P 1 _).map _
  let F (u : S) := cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)
  have hmem (z : QuiverHeckeAlgebra P (n + 1)) :
      z ∈ cornerSubmodule k ei ej ↔ ∀ u, (E).symm z u ∈ F u := by
    simp only [F, mem_cornerSubmodule_iff, hi, hj,
      isIdempotentElem_singletonShuffleColourIdempotent,
      ← shuffleConcatEquiv_symm_lastColour_mul_mul]
    exact ⟨fun h u ↦ congrFun (congrArg (E).symm h) u,
      fun h ↦ (E).symm.injective (funext h)⟩
  exact
    { toFun := fun z u ↦ ⟨(E).symm z u, (hmem z).mp z.prop u⟩
      invFun := fun f ↦ ⟨E (fun u ↦ f u), (hmem _).mpr (by simpa only
        [LinearEquiv.symm_apply_apply] using fun u ↦ (f u).prop)⟩
      left_inv := fun z ↦ Subtype.ext ((E).apply_symm_apply z)
      right_inv := fun f ↦ funext fun u ↦ Subtype.ext (congrFun ((E).symm_apply_apply _) u)
      map_add' := fun x y ↦ funext fun u ↦ Subtype.ext (congrFun (map_add (E).symm x.val y.val) u)
      map_smul' := fun c x ↦ funext fun u ↦ Subtype.ext (congrFun (map_smul (E).symm c x.val) u) }

@[simp]
theorem lastColourCornerShuffleEquiv_apply (i j : I)
    (z : cornerSubmodule k (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i))
      (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j))) (u : S) :
    (lastColourCornerShuffleEquiv (P := P) ω hω hprod i j z u :
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) = (E).symm z u := (rfl)

@[simp]
theorem lastColourCornerShuffleEquiv_symm_apply (i j : I)
    (f : ∀ u : S, cornerSubmodule k (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j)) :
    ((lastColourCornerShuffleEquiv (P := P) ω hω hprod i j).symm f :
      QuiverHeckeAlgebra P (n + 1)) = E (fun u ↦ f u) := (rfl)

/-- For distinct last colours, every shuffle fixing the last strand has zero coordinate
in the corner. In particular the identity shuffle contributes only for equal colours. -/
theorem shuffleConcatEquiv_symm_eq_zero_of_lastColour_ne {i j : I} (hij : i ≠ j)
    {z : QuiverHeckeAlgebra P (n + 1)}
    (hz : z ∈ cornerSubmodule k (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i))
      (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)))
    (u : S) (hu : u.val (Fin.last n) = Fin.last n) :
    (E).symm z u = 0 := by
  have hm := (lastColourCornerShuffleEquiv ω hω hprod i j ⟨z, hz⟩ u).prop
  have hfix : u.val.symm (Fin.last n) = Fin.last n := u.val.symm_apply_eq.mpr hu.symm
  rw [lastColourCornerShuffleEquiv_apply, hfix,
    mem_cornerSubmodule_iff k (isIdempotentElem_singletonShuffleColourIdempotent _ _)
      (isIdempotentElem_singletonShuffleColourIdempotent _ _)] at hm
  have hm0 (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) :
      p (Fin.last n) i * x * p (Fin.last n) j = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [singletonShuffleColourIdempotent_last, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
      rw [show e (fun _ : Fin 1 ↦ i) * y = y * e (fun _ : Fin 1 ↦ i) from
        (commute_oneStrand _ _).eq, mul_assoc, e_mul_e, ite_eq_right (fun h ↦ hij (congrFun h 0)),
        mul_zero, TensorProduct.tmul_zero]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  exact hm.symm.trans (hm0 _)

/-- Between distinct last colours the corner is parametrized by exactly the shuffles that
move the last strand. A family of coefficient-corner elements on these shuffles extends
by zero to the full shuffle expansion. -/
def lastColourCornerShuffleEquivOfNe {i j : I} (hij : i ≠ j) :
    cornerSubmodule k (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i))
      (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) ≃ₗ[k]
        (∀ u : {u : S // u.val (Fin.last n) ≠ Fin.last n},
          cornerSubmodule k (p (u.val.val.symm (Fin.last n)) i) (p (Fin.last n) j)) := by
  classical
  let eCorner := lastColourCornerShuffleEquiv (P := P) ω hω hprod i j
  refine LinearEquiv.ofBijective (LinearMap.pi fun u ↦
    (LinearMap.proj u.val).comp eCorner.toLinearMap) ⟨?_, ?_⟩
  · intro x y h
    apply eCorner.injective
    funext u
    have hz {z} (hfix : u.val (Fin.last n) = Fin.last n) : eCorner z u = 0 := by
      apply Subtype.ext
      simpa only [eCorner, lastColourCornerShuffleEquiv_apply, ZeroMemClass.coe_zero] using
        shuffleConcatEquiv_symm_eq_zero_of_lastColour_ne ω hω hprod hij z.prop u hfix
    by_cases hu : u.val (Fin.last n) = Fin.last n
    · rw [hz hu, hz hu]
    · exact congrFun h ⟨u, hu⟩
  · intro f
    let extended (u : S) : cornerSubmodule k
        (p (u.val.symm (Fin.last n)) i) (p (Fin.last n) j) :=
      if hu : u.val (Fin.last n) ≠ Fin.last n then f ⟨u, hu⟩ else 0
    refine ⟨eCorner.symm extended, ?_⟩
    funext u
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_toLinearMap, eCorner.apply_symm_apply, extended, dite_eq_left u.prop]

@[simp]
theorem lastColourCornerShuffleEquivOfNe_apply {i j : I} (hij : i ≠ j)
    (z : cornerSubmodule k (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i))
      (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)))
    (u : {u : S // u.val (Fin.last n) ≠ Fin.last n}) :
    (lastColourCornerShuffleEquivOfNe (P := P) ω hω hprod hij z u :
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) = (E).symm z u.val := (rfl)

/-- The inverse for distinct last colours uses the shuffle expansion of the zero-extended
family. -/
@[simp]
theorem lastColourCornerShuffleEquivOfNe_symm_apply {i j : I} (hij : i ≠ j)
    (f : ∀ u : {u : S // u.val (Fin.last n) ≠ Fin.last n},
      cornerSubmodule k (p (u.val.val.symm (Fin.last n)) i) (p (Fin.last n) j)) :
    ((lastColourCornerShuffleEquivOfNe (P := P) ω hω hprod hij).symm f :
      QuiverHeckeAlgebra P (n + 1)) =
      (E) (fun u ↦ if hu : u.val (Fin.last n) ≠ Fin.last n then ↑(f ⟨u, hu⟩) else 0) := by
  let c := lastColourCornerShuffleEquivOfNe (P := P) ω hω hprod hij
  apply (E).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext u
  by_cases hu : u.val (Fin.last n) ≠ Fin.last n
  · rw [dite_eq_left hu]
    exact (lastColourCornerShuffleEquivOfNe_apply ω hω hprod hij (c.symm f) ⟨u, hu⟩).symm.trans
      (congrArg (fun g ↦ (g ⟨u, hu⟩ : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1))
        (c.apply_symm_apply f))
  · rw [dite_eq_right hu]
    exact shuffleConcatEquiv_symm_eq_zero_of_lastColour_ne ω hω hprod hij
      (c.symm f).prop u (not_ne_iff.mp hu)

end Coordinates

end TauCeti.KLR.QuiverHeckeAlgebra
