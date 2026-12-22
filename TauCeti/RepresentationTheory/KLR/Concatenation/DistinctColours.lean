/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic.LastLetter
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Commuting
public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# The Mackey isomorphism `FⱼEᵢ ≅ EᵢFⱼ` for distinct colours

Let `e(n, i)` be the idempotent of `Rₙ₊₁` selecting the colour sequences whose last colour is `i`
(`TauCeti.KLR.QuiverHeckeAlgebra.lastColorIdempotent`). Placing `Rₙ` on the first `n` strands and
cutting by `e(n, i)` is a unital map `Rₙ → e(n, i) Rₙ₊₁ e(n, i)`
(`TauCeti.KLR.QuiverHeckeAlgebra.lastColorMap`). Along it,

* restriction `Eᵢ M = e(n, i)M` takes `Rₙ₊₁`-modules to `Rₙ`-modules
  (`TauCeti.KLR.QuiverHeckeAlgebra.colorRestrictionFunctor`), and
* induction `Fᵢ N = Rₙ₊₁ e(n, i) ⊗_{Rₙ} N` takes `Rₙ`-modules to `Rₙ₊₁`-modules
  (`TauCeti.KLR.QuiverHeckeAlgebra.colorInductionFunctor`),

the functors `Eᵢ` and `Fᵢ` on all colour sequences at once, without grading shifts. The main
result is that for distinct colours `i ≠ j` they commute:
`FⱼEᵢ ≅ EᵢFⱼ` as functors on `Rₙ₊₁`-modules
(`TauCeti.KLR.QuiverHeckeAlgebra.colorRestrictionCompColorInductionIso`), through the map
`b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v` crossing the new strand of colour `j` with the last strand of
colour `i`. This is the Mackey theorem for restriction to `(n + 1, 1)` after induction from
`(n + 1, 1)` with distinct last colours: of the two double cosets of `Sₙ₊₁ × S₁` in `Sₙ₊₂`, the
trivial one contributes nothing, as no strand of colour `i` can run straight down to a strand of
colour `j`, and the other one contributes all of `e(n + 1, i) Rₙ₊₂ e(n + 1, j)`. It is the
non-cyclotomic input to Kang–Kashiwara's `FⱼEᵢ ≅ EᵢFⱼ` on cyclotomic modules, whose cyclotomic
half is `TauCeti.KLR.QuiverHeckeAlgebra.mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff`.

Everything holds over every commutative coefficient ring and for all parameters.

## Proof

The forward map comes from the universal property of induction. Its inverse is built from the
freeness of `Rₙ₊₂` over `Rₙ₊₁ ⊗ R₁` on the crossings `ψ_û` of the `(n + 1, 1)`-shuffles `u`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv`). Every shuffle other than the identity is
`(x ⊕ 1) s_n` for an `(n, 1)`-shuffle `x`
(`TauCeti.exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet`), so its
crossing word can be chosen as that of `x` followed by `ψₙ`. An element of
`e(n + 1, i) Rₙ₊₂ e(n + 1, j)` has zero coordinate at the identity, and its coordinate `r ⊗ p` at
`(x ⊕ 1) s_n` is sent to `ψ_x̂ pₙ ⊗ e(n, i) r v`. A one-strand element `p` on strand `n` passes
through the crossing `ψₙ` of two distinct colours to strand `n + 1`
(`TauCeti.KLR.QuiverHeckeAlgebra.blockMap_mul_psi_mul_concat`), which identifies the two
composites with the identity.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.18.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), proof of Theorem 5.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct Pointwise

universe u₁ u₂ v

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup Equiv Equiv.Perm

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-! ### The last-strand idempotents and the first-block map -/

section LastColor

variable (P) (n : ℕ)

/-- The idempotent `e(n, i)` of `Rₙ₊₁` selecting the colour sequences whose last colour is `i`:
the one-strand idempotent `e(i)` placed on the last strand. -/
def lastColorIdempotent (i : I) : QuiverHeckeAlgebra P (n + 1) :=
  blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)

/-- Unfolds `lastColorIdempotent` to the placement of `e(i)` on the last strand. -/
theorem lastColorIdempotent_def (i : I) :
    lastColorIdempotent P n i = blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) := (rfl)

/-- The last-strand idempotent `e(n, i)` is idempotent. -/
theorem isIdempotentElem_lastColorIdempotent (i : I) :
    IsIdempotentElem (lastColorIdempotent P n i) :=
  (isIdempotentElem_e P 1 _).map _

variable {P n}

/-- The placement of `Rₙ` on the first `n` strands commutes with the last-strand idempotents. -/
theorem commute_blockMap_lastColorIdempotent (z : QuiverHeckeAlgebra P n) (i : I) :
    Commute (blockMap P 0 n (n + 1) (by omega) z) (lastColorIdempotent P n i) :=
  commute_blockMap _ _ (by omega) z _

variable (P n)

/-- The unital algebra map `Rₙ → e(n, i) Rₙ₊₁ e(n, i)` placing `Rₙ` on the first `n` strands and
cutting by the last-strand idempotent `e(n, i)`. Restriction and induction along it are the
functors `Eᵢ` and `Fᵢ` on all colour sequences. -/
def lastColorMap (i : I) :
    QuiverHeckeAlgebra P n →ₐ[k] (isIdempotentElem_lastColorIdempotent P n i).Corner :=
  (isIdempotentElem_lastColorIdempotent P n i).algHomMul _
    (fun z ↦ commute_blockMap_lastColorIdempotent z i)

/-- `lastColorMap` places `z` on the first `n` strands and multiplies by `e(n, i)`. -/
@[simp]
theorem val_lastColorMap_apply (i : I) (z : QuiverHeckeAlgebra P n) :
    (lastColorMap P n i z).val = blockMap P 0 n (n + 1) (by omega) z * lastColorIdempotent P n i :=
  IsIdempotentElem.val_algHomMul_apply _ _ _ z

/-- **Restriction to the last colour `i`**, `M ↦ e(n, i)M`, from `Rₙ₊₁`-modules to `Rₙ`-modules,
`Rₙ` acting on the first `n` strands. This is the functor `Eᵢ` on all colour sequences, without
grading shift. -/
def colorRestrictionFunctor (i : I) :
    ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)) ⥤ ModuleCat.{v} (QuiverHeckeAlgebra P n) :=
  (isIdempotentElem_lastColorIdempotent P n i).cornerFunctor ⋙
    ModuleCat.restrictScalars (lastColorMap P n i).toRingHom

/-- Unfolds `colorRestrictionFunctor` to the corner functor followed by restriction of scalars. -/
theorem colorRestrictionFunctor_def (i : I) :
    colorRestrictionFunctor.{u₁, u₂, v} P n i =
      (isIdempotentElem_lastColorIdempotent P n i).cornerFunctor ⋙
        ModuleCat.restrictScalars (lastColorMap P n i).toRingHom :=
  (rfl)

/-- **Induction with last colour `i`**, `N ↦ Rₙ₊₁ e(n, i) ⊗_{Rₙ} N`, from `Rₙ`-modules to
`Rₙ₊₁`-modules. This is the functor `Fᵢ` on all colour sequences. -/
abbrev colorInductionFunctor (i : I) :
    ModuleCat.{v} (QuiverHeckeAlgebra P n) ⥤
      ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1)) :=
  IsIdempotentElem.Induction.functor (isIdempotentElem_lastColorIdempotent P n i)
    (lastColorMap P n i).toRingHom

end LastColor

/-! ### Moving the last two strands through the last crossing -/

section Crossing

variable {n : ℕ}

/-- A one-strand idempotent moves through `ψₙ` between the strands `n` and `n + 1` that it
exchanges. -/
private theorem blockMap_e_mul_psi_of_swap {a b : ℕ} (ha : a + 1 ≤ n + 1 + 1)
    (hb : b + 1 ≤ n + 1 + 1)
    (hab : Equiv.swap (⟨n, by omega⟩ : Fin (n + 1 + 1)) ⟨n + 1, by omega⟩ ⟨b, by omega⟩ =
      ⟨a, by omega⟩) (l : Fin 1 → I) :
    blockMap P a 1 (n + 1 + 1) ha (e l) * psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ * blockMap P b 1 (n + 1 + 1) hb (e l) := by
  refine eq_of_forall_e_mul_eq fun s ↦ ?_
  rw [← mul_assoc, e_mul_blockMap_e, ← mul_assoc, e_mul_psi, mul_assoc, e_mul_blockMap_e]
  have hs : (fun r : Fin 1 ↦ (s ∘ Equiv.swap (⟨n, by omega⟩ : Fin (n + 1 + 1)) ⟨n + 1, by omega⟩)
      ⟨b + r, by omega⟩) = fun r : Fin 1 ↦ s ⟨a + r, by omega⟩ := funext fun r ↦ by
    rw [Fin.fin_one_eq_zero r]
    simpa using congrArg s hab
  rw [hs]
  split_ifs <;> simp [e_mul_psi]

/-- A one-strand idempotent on strand `n` moves through `ψₙ` to strand `n + 1`. -/
theorem blockMap_e_mul_psi (l : Fin 1 → I) :
    blockMap P n 1 (n + 1 + 1) (by omega) (e l) * psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e l) :=
  blockMap_e_mul_psi_of_swap _ _ (Equiv.swap_apply_right _ _) l

/-- A one-strand idempotent on strand `n + 1` moves through `ψₙ` to strand `n`. -/
theorem blockMap_last_e_mul_psi (l : Fin 1 → I) :
    blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e l) *
        psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ * blockMap P n 1 (n + 1 + 1) (by omega) (e l) :=
  blockMap_e_mul_psi_of_swap _ _ (Equiv.swap_apply_left _ _) l

/-- The idempotent `e(n, i) ⊗ e(j)` of `Rₙ₊₂`, as a product of one-strand idempotents on the last
two strands. -/
theorem concat_lastColorIdempotent_tmul_e (i j : I) :
    concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) =
      blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ i) *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e fun _ ↦ j) := by
  rw [concat_tmul, lastColorIdempotent_def, blockMap_blockMap]
  simp only [Nat.zero_add]

/-- Cutting `ψₙ` by the last-strand idempotents of colours `i` above and `j` below leaves `ψₙ`
followed by the idempotent `e(n, i) ⊗ e(j)` reading `i` on strand `n` and `j` on strand `n + 1`. -/
theorem lastColorIdempotent_mul_psi_mul_lastColorIdempotent (i j : I) :
    lastColorIdempotent P (n + 1) i * psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        lastColorIdempotent P (n + 1) j =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) := by
  rw [concat_lastColorIdempotent_tmul_e, lastColorIdempotent_def, lastColorIdempotent_def,
    blockMap_last_e_mul_psi, mul_assoc]

/-- Cutting a sequence idempotent by `e(n, i) ⊗ e(j)` keeps it exactly when the sequence reads
`i` and `j` on the last two strands. -/
private theorem concat_lastColorIdempotent_tmul_e_mul_e (i j : I) (s : Fin (n + 1 + 1) → I) :
    concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * e s =
      if s ⟨n, by omega⟩ = i ∧ s ⟨n + 1, by omega⟩ = j then e s else 0 := by
  have h (a : ℕ) (ha : a + 1 ≤ n + 1 + 1) (l : I) :
      ((fun r : Fin 1 ↦ s ⟨a + r, by omega⟩) = fun _ ↦ l) ↔ s ⟨a, by omega⟩ = l :=
    ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ funext fun r ↦ by
      rw [Fin.fin_one_eq_zero r]; simpa using h⟩
  have h₁ := h n (by omega) i
  have h₂ := h (n + 1) (by omega) j
  rw [concat_lastColorIdempotent_tmul_e, mul_assoc]
  simp only [blockMap_e_mul_e, mul_ite, mul_zero, ite_and]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- **A dot on strand `n` passes through the cut crossing.** For distinct colours `i ≠ j`,
`yₙ ψₙ (e(n, i) ⊗ e(j)) = ψₙ (e(n, i) ⊗ e(j)) yₙ₊₁`. -/
private theorem y_mul_psi_mul_concat {i j : I} (hij : i ≠ j) :
    y (P := P) ⟨n, by omega⟩ * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        y ⟨n + 1, by omega⟩ := by
  refine eq_of_forall_mul_e_eq fun s ↦ ?_
  simp only [mul_assoc, (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq]
  rw [← mul_assoc (concat P (n + 1) 1 _) (e s), concat_lastColorIdempotent_tmul_e_mul_e]
  split_ifs with hs
  · have hne : s ⟨n, by omega⟩ ≠ s ⟨n + 1, by omega⟩ := by rw [hs.1, hs.2]; exact hij
    rw [← (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq, ← mul_assoc, ← mul_assoc]
    exact (psi_mul_y_mul_e_of_ne (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ s hne).symm
  · simp

/-- **One strand of colour `j` passes through the crossing from a strand of colour `i ≠ j`.**
Placing `p ∈ R₁` on strand `n` before the cut crossing `ψₙ (e(n, i) ⊗ e(j))` is placing it on
strand `n + 1` after it. -/
theorem blockMap_mul_psi_mul_concat {i j : I} (hij : i ≠ j) (p : QuiverHeckeAlgebra P 1) :
    blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) p := by
  refine map_mul_eq_mul_map_of_generators _ _ _ (fun l ↦ ?_) (fun r ↦ ?_) (fun r ↦ r.elim0) p
  · have hc : Commute (concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j))
        (blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e l)) := by
      rw [concat_lastColorIdempotent_tmul_e]
      refine Commute.mul_left (commute_blockMap _ _ (by omega) _ _) ?_
      rw [commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand _ _).eq]
    rw [← mul_assoc, blockMap_e_mul_psi, mul_assoc, ← hc.eq, mul_assoc]
  · rw [Fin.fin_one_eq_zero r, blockMap_y, blockMap_y]
    exact y_mul_psi_mul_concat hij

/-- Placing `e(n, j)` on the first `n + 1` strands of `Rₙ₊₂` reads `j` on strand `n`. -/
theorem blockMap_lastColorIdempotent (j : I) :
    blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n j) =
      blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ j) := by
  rw [lastColorIdempotent_def, blockMap_blockMap]
  simp only [Nat.zero_add]

/-- The placement of `Rₙ` on the first `n` strands of `Rₙ₊₂` commutes with the last crossing. -/
theorem commute_blockMap_psi (z : QuiverHeckeAlgebra P n) :
    Commute (blockMap P 0 n (n + 1 + 1) (by omega) z) (psi ⟨n, by omega⟩) := by
  have h : psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ =
      blockMap P n 2 (n + 1 + 1) (by omega) (psi ⟨0, by omega⟩) := by
    rw [blockMap_psi]
    rfl
  rw [h]
  exact commute_blockMap _ _ (by omega) z _

/-- Moving a one-strand element and an element of the first `n + 1` strands across the cut
crossing assembles them into the image of concatenation. -/
private theorem blockMap_mul_psi_mul_concat_mul_blockMap {i j : I} (hij : i ≠ j)
    (p : QuiverHeckeAlgebra P 1) (Y : QuiverHeckeAlgebra P (n + 1)) :
    blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) *
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) Y =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((lastColorIdempotent P n i * Y) ⊗ₜ[k] ((e fun _ ↦ j) * p)) := by
  have hp : blockMap P (n + 1) 1 (n + 1 + 1) (by omega) p = concat P (n + 1) 1 (1 ⊗ₜ[k] p) := by
    rw [concat_tmul, map_one, one_mul]
  have hY : blockMap P 0 (n + 1) (n + 1 + 1) (by omega) Y = concat P (n + 1) 1 (Y ⊗ₜ[k] 1) := by
    rw [concat_tmul, map_one, mul_one]
  rw [blockMap_mul_psi_mul_concat hij, hp, hY, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The algebraic identity behind `Ψ ∘ Φ = id`. -/
private theorem lastColorIdempotent_mul_blockMap_mul_concat {i j : I} (hij : i ≠ j)
    (X : QuiverHeckeAlgebra P (n + 1)) (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1) :
    lastColorIdempotent P (n + 1) i * (blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
        (X * concat P n 1 (r ⊗ₜ[k] p)) * (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩)) *
        lastColorIdempotent P (n + 1) j =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X * psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) ⊗ₜ[k]
          ((e fun _ ↦ j) * p)) := by
  have hZ := (commute_blockMap_lastColorIdempotent (n := n + 1) (X * concat P n 1 (r ⊗ₜ[k] p)) i)
  have hγ : Commute (blockMap P 0 n (n + 1 + 1) (by omega) r)
      (blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j))) := by
    refine (commute_blockMap _ _ (by omega) _ _).mul_right
      ((commute_blockMap_psi r).mul_right ?_)
    rw [concat_lastColorIdempotent_tmul_e]
    exact (commute_blockMap _ _ (by omega) _ _).mul_right (commute_blockMap _ _ (by omega) _ _)
  calc _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (X * concat P n 1 (r ⊗ₜ[k] p)) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩ *
          lastColorIdempotent P (n + 1) j) := by
        rw [← mul_assoc, ← hZ.eq]
        simp only [mul_assoc]
        rw [← mul_assoc (lastColorIdempotent P (n + 1) i) (lastColorIdempotent P (n + 1) i),
          (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq]
    _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X *
        (blockMap P 0 n (n + 1 + 1) (by omega) r * (blockMap P n 1 (n + 1 + 1) (by omega) p *
          (psi ⟨n, by omega⟩ *
            concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)))) := by
        rw [lastColorIdempotent_mul_psi_mul_lastColorIdempotent, map_mul, concat_tmul, map_mul,
          blockMap_blockMap, blockMap_blockMap]
        simp only [Nat.zero_add, mul_assoc]
    _ = _ := by
        rw [hγ.eq, show blockMap P 0 n (n + 1 + 1) (by omega) r =
          blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (blockMap P 0 n (n + 1) (by omega) r) by
            rw [blockMap_blockMap], blockMap_mul_psi_mul_concat_mul_blockMap hij,
          (commute_blockMap_lastColorIdempotent r i).eq, mul_assoc]

/-- The algebraic identity behind `Φ ∘ Ψ = id`. -/
private theorem blockMap_mul_lastColorIdempotent_mul_psi_mul_blockMap {i j : I} (hij : i ≠ j)
    (X r : QuiverHeckeAlgebra P (n + 1)) (p : QuiverHeckeAlgebra P 1) :
    blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (X * blockMap P n 1 (n + 1) (by omega) p) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) *
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r) *
          lastColorIdempotent P (n + 1) j) =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X * psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * (r ⊗ₜ[k] p)) := by
  have hc := (commute_blockMap_lastColorIdempotent (n := n + 1) (lastColorIdempotent P n i * r) j)
  calc _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X *
        (blockMap P n 1 (n + 1 + 1) (by omega) p * (lastColorIdempotent P (n + 1) i *
          psi ⟨n, by omega⟩ * lastColorIdempotent P (n + 1) j) *
          blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r)) := by
        rw [hc.eq, map_mul _ X, blockMap_blockMap]
        simp only [Nat.zero_add, mul_assoc]
    _ = _ := by
        rw [lastColorIdempotent_mul_psi_mul_lastColorIdempotent,
          blockMap_mul_psi_mul_concat_mul_blockMap hij,
          ← mul_assoc (lastColorIdempotent P n i) (lastColorIdempotent P n i),
          (isIdempotentElem_lastColorIdempotent P n i).eq, Algebra.TensorProduct.tmul_mul_tmul,
          mul_assoc]

end Crossing

/-! ### Reduced words for the `(n + 1, 1)`-shuffles through the last crossing -/

section Words

variable (n : ℕ)

/-- The `(n + 1, 1)`-shuffles other than the identity: the permutations `(x ⊕ 1) s_n` with `x`
an `(n, 1)`-shuffle. -/
private def IsCrossingShuffle (u : Perm (Fin (n + 1 + 1))) : Prop :=
  ∃ x, (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x ∧
    u = finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩

open Classical in
/-- Reduced words for the `(n + 1, 1)`-shuffles: on `(x ⊕ 1) s_n`, the chosen reduced word of `x`
followed by `s_n`. -/
private def mackeyWord (u : Perm (Fin (n + 1 + 1))) : List (Fin (n + 1 + 1 - 1)) :=
  if h : IsCrossingShuffle n u then
    ((permCoxeterSystem (n + 1)).reducedWord h.choose).map
      (fun r : Fin (n + 1 - 1) ↦ (⟨r, by omega⟩ : Fin (n + 1 + 1 - 1))) ++ [⟨n, by omega⟩]
  else (permCoxeterSystem (n + 1 + 1)).reducedWord u

private theorem isReduced_mackeyWord (u : Perm (Fin (n + 1 + 1))) :
    (permCoxeterSystem (n + 1 + 1)).IsReduced (mackeyWord n u) := by
  unfold mackeyWord
  split_ifs with h
  · exact ((permCoxeterSystem (n + 1)).isReduced_reducedWord _).map_append_singleton
  · exact (permCoxeterSystem _).isReduced_reducedWord u

private theorem wordProd_mackeyWord (u : Perm (Fin (n + 1 + 1))) :
    (permCoxeterSystem (n + 1 + 1)).wordProd (mackeyWord n u) = u := by
  unfold mackeyWord
  split_ifs with h
  · rw [permCoxeterSystem_wordProd_map_append_singleton,
      CoxeterSystem.wordProd_reducedWord, ← h.choose_spec.2]
  · exact (permCoxeterSystem _).wordProd_reducedWord u

private theorem mackeyWord_of_not_isCrossingShuffle {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u)
    (h : ¬ IsCrossingShuffle n u) : mackeyWord n u = [] := by
  have hu1 : u = 1 := by
    by_contra hne
    exact h (exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet hu hne)
  rw [mackeyWord, dite_eq_right_of_eq_false (eq_false h), hu1, CoxeterSystem.reducedWord_one]

/-- The crossing word of a crossing shuffle `(x ⊕ 1) s_n` is the crossing word of `x` on the
first `n + 1` strands followed by `ψₙ`. -/
private theorem psi_prod_mackeyWord {u : Perm (Fin (n + 1 + 1))} (h : IsCrossingShuffle n u) :
    ((mackeyWord n u).map (psi (P := P))).prod =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          ((((permCoxeterSystem (n + 1)).reducedWord h.choose).map (psi (P := P))).prod) *
        psi ⟨n, by omega⟩ := by
  rw [mackeyWord, dite_eq_left_of_eq_true (eq_true h), List.map_append, List.prod_append,
    map_list_prod, List.map_map, List.map_map]
  congr 2
  · refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, blockMap_psi, Nat.zero_add]
  · simp

/-- Two crossing shuffles `(x ⊕ 1) s_n` determine `x`. -/
private theorem isCrossingShuffle_choose_eq {x : Perm (Fin (n + 1))}
    (h : IsCrossingShuffle n (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩)) :
    h.choose = x := by
  have h' : finSumPermHom (n + 1) 1 (h.choose, 1) = finSumPermHom (n + 1) 1 (x, 1) := by
    rw [finSumPermHom_apply, finSumPermHom_apply]
    exact (mul_left_inj _).mp h.choose_spec.2.symm
  exact congrArg Prod.fst (finSumPermHom_injective _ _ h')

end Words

section Mackey

variable {n : ℕ} {i j : I}

section Restriction

variable (P n i) (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

/-- The additive inclusion of `e(n, i)M` into `M`. -/
def colorRestrictionInclusion : (colorRestrictionFunctor P n i).obj M →+ M where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Elements of `e(n, i)M` are determined by their image in `M`. -/
theorem colorRestrictionInclusion_injective :
    Function.Injective (colorRestrictionInclusion P n i M) :=
  Subtype.val_injective

variable {P n i M}

/-- Two elements of `e(n, i)M` with the same image in `M` are equal. -/
@[ext]
theorem colorRestriction_ext {x y : (colorRestrictionFunctor P n i).obj M}
    (h : colorRestrictionInclusion P n i M x = colorRestrictionInclusion P n i M y) : x = y :=
  colorRestrictionInclusion_injective P n i M h

/-- The element of `e(n, i)M` given by a vector of `M` fixed by `e(n, i)`. -/
def colorRestrictionMk (x : M) (hx : lastColorIdempotent P n i • x = x) :
    (colorRestrictionFunctor P n i).obj M :=
  -- Restricting scalars keeps the carrier, which is the piece `e(n, i) • M` of the corner functor.
  ⟨x, (isIdempotentElem_lastColorIdempotent P n i).mem_smul_top_iff_smul_eq_self.mpr hx⟩

/-- The inclusion of a constructed element of `e(n, i)M` is the original vector. -/
@[simp]
theorem colorRestrictionInclusion_colorRestrictionMk (x : M)
    (hx : lastColorIdempotent P n i • x = x) :
    colorRestrictionInclusion P n i M (colorRestrictionMk x hx) = x :=
  (rfl)

/-- The vectors of `e(n, i)M` are fixed by `e(n, i)`. -/
@[simp]
theorem lastColorIdempotent_smul_colorRestrictionInclusion
    (x : (colorRestrictionFunctor P n i).obj M) :
    lastColorIdempotent P n i • colorRestrictionInclusion P n i M x =
      colorRestrictionInclusion P n i M x :=
  -- The carrier of `e(n, i)M` is the piece `e(n, i) • M`.
  (isIdempotentElem_lastColorIdempotent P n i).smul_eq_self_of_mem_smul_top x.property

/-- `Rₙ` acts on `e(n, i)M` through its placement on the first `n` strands. -/
@[simp]
theorem colorRestrictionInclusion_smul (a : QuiverHeckeAlgebra P n)
    (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i M (a • x) =
      blockMap P 0 n (n + 1) (by omega) a • colorRestrictionInclusion P n i M x := by
  -- `Rₙ` acts on `e(n, i)M` through the corner ring, by restriction of scalars.
  have h : colorRestrictionInclusion P n i M (a • x) =
      (lastColorMap P n i a).val • colorRestrictionInclusion P n i M x := rfl
  rw [h, val_lastColorMap_apply, mul_smul, lastColorIdempotent_smul_colorRestrictionInclusion]

/-- Restriction to the last colour acts on homomorphisms by restricting them. -/
@[simp]
theorem colorRestrictionInclusion_map {N : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))}
    (f : M ⟶ N) (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i N ((colorRestrictionFunctor P n i).map f x) =
      f (colorRestrictionInclusion P n i M x) :=
  IsIdempotentElem.coe_cornerFunctor_map_hom_apply (isIdempotentElem_lastColorIdempotent P n i) _ x

end Restriction

section Forward

/-- The algebraic identity behind the semilinearity of the Mackey map. -/
private theorem lastColorIdempotent_mul_psi_mul_blockMap (a : QuiverHeckeAlgebra P n) :
    lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩ *
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (blockMap P 0 n (n + 1) (by omega) a) *
          lastColorIdempotent P (n + 1) j =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          (blockMap P 0 n (n + 1) (by omega) a * lastColorIdempotent P n j) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) *
          lastColorIdempotent P (n + 1) j := by
  have hc := commute_blockMap_lastColorIdempotent (n := n + 1)
    (blockMap P 0 n (n + 1) (by omega) a) i
  rw [map_mul, blockMap_lastColorIdempotent, blockMap_blockMap] at *
  simp only [Nat.zero_add] at *
  rw [mul_assoc (lastColorIdempotent P (n + 1) i), ← (commute_blockMap_psi a).eq, ← mul_assoc,
    ← hc.eq]
  have h₁ : Commute (blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ j))
      (lastColorIdempotent P (n + 1) i) := by
    rw [lastColorIdempotent_def]
    exact commute_blockMap (a := n) (b := n + 1) (n := 1) (n' := 1) (by omega) (by omega)
      (by omega) _ _
  simp only [mul_assoc]
  rw [h₁.left_comm, ← mul_assoc (blockMap P n 1 (n + 1 + 1) _ _), blockMap_e_mul_psi, mul_assoc,
    ← lastColorIdempotent_def, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq]

variable (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

variable (j) in
/-- `FⱼM = Rₙ₊₂ e(n + 1, j) ⊗_{Rₙ₊₁} M`, as a module. -/
private abbrev IndM : ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1 + 1)) :=
  ModuleCat.of _ (IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P (n + 1) j)
    (lastColorMap P (n + 1) j).toRingHom M)

variable (i j) in
/-- The element `e(n + 1, i) ψₙ ⊗ v` of `EᵢFⱼM`, for `v ∈ EᵢM`. -/
private def mackeyMapAux (v : (colorRestrictionFunctor P n i).obj M) :
    (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) :=
  colorRestrictionMk (M := IndM j M)
    (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom
      (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) (colorRestrictionInclusion P n i M v))
    (by
      rw [IsIdempotentElem.Induction.smul_tmul, ← mul_assoc,
        (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq])

private theorem colorRestrictionInclusion_mackeyMapAux
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i _ (mackeyMapAux i j M v) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩)
        (colorRestrictionInclusion P n i M v) :=
  colorRestrictionInclusion_colorRestrictionMk _ _

/-- Two left factors with the same product with `e(l, j)` give the same tensor. -/
private theorem tmul_eq_tmul_of_mul_eq {l : ℕ} {N : Type*} [AddCommGroup N]
    [Module (QuiverHeckeAlgebra P l) N] {X Y : QuiverHeckeAlgebra P (l + 1)} (m : N)
    (h : X * lastColorIdempotent P l j = Y * lastColorIdempotent P l j) :
    IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P l j)
        (lastColorMap P l j).toRingHom X m =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P l j)
        (lastColorMap P l j).toRingHom Y m := by
  rw [← IsIdempotentElem.Induction.tmul_mul_self X, h, IsIdempotentElem.Induction.tmul_mul_self]

variable (i j) in
/-- The `Rₙ`-semilinear map `v ↦ e(n + 1, i) ψₙ ⊗ v` from `EᵢM` into the piece `e(n, j)EᵢFⱼM`. -/
private def mackeyMapGen :
    (colorRestrictionFunctor P n i).obj M →ₛₗ[(lastColorMap P n j).toRingHom]
      ↥(lastColorIdempotent P n j •
        (⊤ : Submodule ℤ ((colorRestrictionFunctor P (n + 1) i).obj (IndM j M)))) where
  toFun v := ⟨mackeyMapAux i j M v,
    (isIdempotentElem_lastColorIdempotent P n j).mem_smul_top_iff_smul_eq_self.mpr (by
      ext
      rw [colorRestrictionInclusion_smul, colorRestrictionInclusion_mackeyMapAux,
        IsIdempotentElem.Induction.smul_tmul]
      refine tmul_eq_tmul_of_mul_eq _ ?_
      have h := lastColorIdempotent_mul_psi_mul_blockMap (P := P) (n := n) (i := i) (j := j) 1
      rw [map_one, map_one, one_mul, mul_one] at h
      rw [h])⟩
  map_add' v w := Subtype.ext (by
    ext
    dsimp only
    rw [Submodule.coe_add, map_add, colorRestrictionInclusion_mackeyMapAux,
      colorRestrictionInclusion_mackeyMapAux, colorRestrictionInclusion_mackeyMapAux, map_add,
      IsIdempotentElem.Induction.tmul_add])
  map_smul' a v := Subtype.ext (by
    ext
    rw [IsIdempotentElem.Corner.coe_smul]
    dsimp only
    rw [colorRestrictionInclusion_smul,
      colorRestrictionInclusion_mackeyMapAux, colorRestrictionInclusion_mackeyMapAux,
      colorRestrictionInclusion_smul, IsIdempotentElem.Induction.tmul_smul,
      IsIdempotentElem.Induction.smul_tmul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, val_lastColorMap_apply]
    refine tmul_eq_tmul_of_mul_eq _ ?_
    simpa only [mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq] using
      lastColorIdempotent_mul_psi_mul_blockMap (i := i) (j := j) a)

variable (i j) in
/-- **The Mackey map** `FⱼEᵢM → EᵢFⱼM`, `b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`. -/
private def mackeyHom :
    IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) →ₗ[
          QuiverHeckeAlgebra P (n + 1)] (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) :=
  IsIdempotentElem.Induction.lift (mackeyMapGen i j M)

private theorem colorRestrictionInclusion_mackeyHom_tmul (b : QuiverHeckeAlgebra P (n + 1))
    (w : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i _ (mackeyHom i j M
        (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
          (lastColorMap P n j).toRingHom b w)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) b *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))
        (colorRestrictionInclusion P n i M w) := by
  rw [mackeyHom, IsIdempotentElem.Induction.lift_tmul, colorRestrictionInclusion_smul]
  dsimp only [mackeyMapGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [colorRestrictionInclusion_mackeyMapAux, IsIdempotentElem.Induction.smul_tmul]

end Forward

section Inverse

/-! #### Coordinates over the shuffle crossings -/

variable (n) in
/-- The coordinates of `Rₙ₊₂` over the shuffle crossings `ψ_û`, for the reduced words
`mackeyWord`. -/
private abbrev mackeyCoords :
    QuiverHeckeAlgebra P (n + 1 + 1) ≃ₗ[k]
      ({u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u} →
        QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) :=
  (shuffleConcatEquiv P (mackeyWord n) (fun u _ ↦ isReduced_mackeyWord n u)
    (fun u _ ↦ wordProd_mackeyWord n u)).symm

open scoped Classical in
private theorem eq_sum_mackeyCoords (z : QuiverHeckeAlgebra P (n + 1 + 1)) :
    z = ∑ u, ((mackeyWord n u.val).map psi).prod * concat P (n + 1) 1 (mackeyCoords n z u) := by
  rw [← shuffleConcatMap_apply, ← shuffleConcatEquiv_apply (mackeyWord n)
    (fun u _ ↦ isReduced_mackeyWord n u) (fun u _ ↦ wordProd_mackeyWord n u),
    LinearEquiv.apply_symm_apply]

open Classical in
variable (n i) in
/-- The left action of `e(n + 1, i)` on the shuffle coordinates. -/
private def mackeyCoordsFactor (u : Perm (Fin (n + 1 + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 :=
  if IsCrossingShuffle n u then lastColorIdempotent P n i ⊗ₜ[k] 1 else 1 ⊗ₜ[k] e fun _ ↦ i

private theorem lastColorIdempotent_mul_psi_prod_mackeyWord {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u) :
    lastColorIdempotent P (n + 1) i * ((mackeyWord n u).map psi).prod =
      ((mackeyWord n u).map psi).prod * concat P (n + 1) 1 (mackeyCoordsFactor n i u) := by
  unfold mackeyCoordsFactor
  split_ifs with h
  · rw [psi_prod_mackeyWord n h, ← mul_assoc,
      (commute_blockMap_lastColorIdempotent (n := n + 1) _ i).symm.eq, mul_assoc,
      lastColorIdempotent_def, blockMap_last_e_mul_psi, concat_tmul, map_one, mul_one,
      blockMap_lastColorIdempotent, mul_assoc]
  · rw [mackeyWord_of_not_isCrossingShuffle n hu h, List.map_nil, List.prod_nil, one_mul,
      mul_one, concat_tmul, map_one, one_mul, lastColorIdempotent_def]

open scoped Classical in
private theorem mackeyCoords_lastColorIdempotent_mul (z : QuiverHeckeAlgebra P (n + 1 + 1)) :
    mackeyCoords n (lastColorIdempotent P (n + 1) i * z) =
      fun u ↦ mackeyCoordsFactor n i u.val * mackeyCoords n z u := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [shuffleConcatEquiv_apply, shuffleConcatMap_apply]
  conv_lhs => rw [eq_sum_mackeyCoords z]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, ← mul_assoc, ← mul_assoc, lastColorIdempotent_mul_psi_prod_mackeyWord u.property]

/-- Elements `1 ⊗ q` commute with `Rₙ₊₁ ⊗ R₁`, since `R₁` is commutative. -/
private theorem commute_one_tmul (q : QuiverHeckeAlgebra P 1)
    (c : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) :
    Commute ((1 : QuiverHeckeAlgebra P (n + 1)) ⊗ₜ[k] q) c := by
  induction c using TensorProduct.inductionOn with
  | tmul r p =>
    rw [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, (commute_oneStrand q p).eq]
  | add c c' hc hc' => exact hc.add_right hc'

/-- The shuffle coordinates of an element of the corner `e(n + 1, i) Rₙ₊₂ e(n + 1, j)`: at a
crossing shuffle they are fixed by `e(n, i) ⊗ e(j)`, and at the identity they vanish. -/
private theorem mackeyCoords_of_mem_corner (hij : i ≠ j) {z : QuiverHeckeAlgebra P (n + 1 + 1)}
    (hl : lastColorIdempotent P (n + 1) i * z = z) (hr : z * lastColorIdempotent P (n + 1) j = z)
    (u : {u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u}) :
    (IsCrossingShuffle n u.val →
      (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * mackeyCoords n z u = mackeyCoords n z u) ∧
    (¬ IsCrossingShuffle n u.val → mackeyCoords n z u = 0) := by
  have hR : mackeyCoords n z u = mackeyCoords n z u * (1 ⊗ₜ[k] e fun _ ↦ j) := by
    have h := congrFun (shuffleConcatEquiv_symm_mul_concat (P := P) (mackeyWord n)
      (fun u _ ↦ isReduced_mackeyWord n u) (fun u _ ↦ wordProd_mackeyWord n u) z
      (1 ⊗ₜ[k] e fun _ ↦ j)) u
    rwa [concat_tmul, map_one, one_mul, ← lastColorIdempotent_def, hr] at h
  have hL := congrFun (mackeyCoords_lastColorIdempotent_mul (i := i) z) u
  rw [hl] at hL
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [mackeyCoordsFactor, h, ↓reduceIte] at hL
    have hsplit : (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) =
        (lastColorIdempotent P n i ⊗ₜ[k] (1 : QuiverHeckeAlgebra P 1)) *
          ((1 : QuiverHeckeAlgebra P (n + 1)) ⊗ₜ[k] e fun _ ↦ j) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, mul_assoc, (commute_one_tmul _ _).eq, ← mul_assoc, ← hL, ← hR]
  · simp only [mackeyCoordsFactor, h, ↓reduceIte] at hL
    rw [hL, hR, ← mul_assoc, (commute_one_tmul _ _).eq, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, e_mul_e,
      ite_eq_right fun h' ↦ absurd (congrFun h' 0) hij, TensorProduct.tmul_zero, mul_zero]

/-! #### The inverse map -/

variable (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

variable (i j) in
/-- `(r, p, m) ↦ ψ_x̂ pₙ ⊗ e(n, i) r m`, the inverse Mackey map on the coordinate `r ⊗ p` at the
crossing shuffle `(x ⊕ 1) s_n`. -/
private def mackeyInvAux (x : Perm (Fin (n + 1))) :
    QuiverHeckeAlgebra P (n + 1) →+ QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  AddMonoidHom.mk' (fun r ↦ AddMonoidHom.mk' (fun p ↦ AddMonoidHom.mk' (fun m ↦
      IsIdempotentElem.Induction.tmul _ _
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod *
          blockMap P n 1 (n + 1) (by omega) p)
        (colorRestrictionMk (lastColorIdempotent P n i • r • m)
          (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq])))
      (fun m m' ↦ by
        rw [← IsIdempotentElem.Induction.tmul_add]
        congr 1
        ext
        simp only [colorRestrictionInclusion_colorRestrictionMk, map_add, smul_add]))
    (fun p p' ↦ by
      ext m
      simp only [map_add, mul_add, IsIdempotentElem.Induction.add_tmul, AddMonoidHom.mk'_apply,
        add_apply]))
  (fun r r' ↦ by
    ext p m
    simp only [AddMonoidHom.mk'_apply, add_apply]
    rw [← IsIdempotentElem.Induction.tmul_add]
    congr 1
    ext
    simp only [colorRestrictionInclusion_colorRestrictionMk, map_add, add_smul, smul_add])

private theorem mackeyInvAux_apply (x : Perm (Fin (n + 1))) (r : QuiverHeckeAlgebra P (n + 1))
    (p : QuiverHeckeAlgebra P 1) (m : M) :
    mackeyInvAux i j M x r p m = IsIdempotentElem.Induction.tmul _ _
      ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod *
        blockMap P n 1 (n + 1) (by omega) p)
      (colorRestrictionMk (lastColorIdempotent P n i • r • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq])) :=
  rfl

variable (i j) in
/-- The inverse Mackey map on the coordinates at the crossing shuffle `(x ⊕ 1) s_n`. -/
private def mackeyInvPiece (x : Perm (Fin (n + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  TensorProduct.liftAddHom (mackeyInvAux i j M x) fun c r p ↦ by
    ext m
    have hmk : colorRestrictionMk (lastColorIdempotent P n i • (c • r) • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) =
        algebraMap k (QuiverHeckeAlgebra P n) c • colorRestrictionMk
          (lastColorIdempotent P n i • r • m)
          (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) := by
      ext
      rw [colorRestrictionInclusion_smul, AlgHom.commutes,
        colorRestrictionInclusion_colorRestrictionMk, colorRestrictionInclusion_colorRestrictionMk]
      simp only [Algebra.smul_def, smul_smul, ← mul_assoc]
      rw [Algebra.commutes]
    rw [mackeyInvAux_apply, mackeyInvAux_apply, hmk, IsIdempotentElem.Induction.tmul_smul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      IsIdempotentElem.Corner.val_algebraMap, mul_smul_comm, ← smul_mul_assoc,
      IsIdempotentElem.Induction.tmul_mul_self, map_smul]

open Classical in
variable (i j) in
/-- The inverse Mackey map on the coordinate at a shuffle: zero at the identity. -/
private def mackeyInvSummand (u : Perm (Fin (n + 1 + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  if h : IsCrossingShuffle n u then mackeyInvPiece i j M h.choose else 0

/-- The inverse pieces are right linear over `Rₙ₊₁ ⊗ 1`. -/
private theorem mackeyInvSummand_mul_tmul_one (u : Perm (Fin (n + 1 + 1)))
    (c : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1)
    (a : QuiverHeckeAlgebra P (n + 1)) (m : M) :
    mackeyInvSummand i j M u (c * (a ⊗ₜ[k] 1)) m = mackeyInvSummand i j M u c (a • m) := by
  unfold mackeyInvSummand
  split_ifs with h
  · induction c using TensorProduct.inductionOn with
    | tmul r p =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mackeyInvPiece,
        TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul, mackeyInvAux_apply,
        mackeyInvAux_apply]
      simp only [mul_smul]
    | add c c' hc hc' => rw [add_mul, map_add, map_add, add_apply, add_apply, hc, hc']
  · rfl

open scoped Classical in
variable (i j) in
/-- The balanced biadditive map `(b e(n + 1, j), m) ↦ ∑ᵤ Ψᵤ(coordinates of e(n + 1, i) b)(m)`. -/
private def mackeyInvBilin :
    IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  AddMonoidHom.mk' (fun b ↦ ∑ u, mackeyInvSummand i j M u.val
      (mackeyCoords n (lastColorIdempotent P (n + 1) i * b.val) u))
    (fun b b' ↦ by
      simp only [IsIdempotentElem.InductionBimodule.val_add, mul_add, map_add, Pi.add_apply,
        Finset.sum_add_distrib])

open scoped Classical in
private theorem mackeyInvBilin_apply
    (b : IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom) (m : M) :
    mackeyInvBilin i j M b m = ∑ u, mackeyInvSummand i j M u.val
      (mackeyCoords n (lastColorIdempotent P (n + 1) i * b.val) u) m := by
  rw [mackeyInvBilin, AddMonoidHom.mk'_apply]
  exact map_sum (AddMonoidHom.eval m) _ _

private theorem mackeyInvBilin_balanced (a : QuiverHeckeAlgebra P (n + 1))
    (b : IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom) (m : M) :
    mackeyInvBilin i j M (op a • b) m = mackeyInvBilin i j M b (a • m) := by
  have hb : lastColorIdempotent P (n + 1) i * (op a • b).val =
      lastColorIdempotent P (n + 1) i * b.val * concat P (n + 1) 1 (a ⊗ₜ[k] 1) := by
    have hφ : ((lastColorMap P (n + 1) j).toRingHom a).val =
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) a * lastColorIdempotent P (n + 1) j :=
      val_lastColorMap_apply P (n + 1) j a
    rw [IsIdempotentElem.InductionBimodule.val_op_smul, hφ, concat_tmul, map_one, mul_one,
      (commute_blockMap_lastColorIdempotent (n := n + 1) a j).eq, ← mul_assoc b.val,
      IsIdempotentElem.InductionBimodule.val_mul_self, mul_assoc]
  rw [mackeyInvBilin_apply, mackeyInvBilin_apply, hb, shuffleConcatEquiv_symm_mul_concat]
  exact Finset.sum_congr rfl fun u _ ↦ mackeyInvSummand_mul_tmul_one M _ _ a m

variable (i j) in
/-- The inverse Mackey map on all of `FⱼM`; it factors through `e(n + 1, i)`. -/
private def mackeyInvTensor :
    IndM j M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  BalancedTensorProduct.liftAddHom (mackeyInvBilin i j M) (mackeyInvBilin_balanced M)

private theorem mackeyInvTensor_tmul (c : QuiverHeckeAlgebra P (n + 1 + 1)) (m : M) :
    mackeyInvTensor i j M (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_lastColorIdempotent P (n + 1) j) (lastColorMap P (n + 1) j).toRingHom
        c m) =
      mackeyInvBilin i j M (IsIdempotentElem.InductionBimodule.mk c) m := by
  rw [mackeyInvTensor, IsIdempotentElem.Induction.tmul_def,
    BalancedTensorProduct.liftAddHom_tmul]

variable (i j) in
/-- **The inverse Mackey map** `EᵢFⱼM → FⱼEᵢM`, through the shuffle coordinates of `Rₙ₊₂`. -/
private def mackeyInv :
    (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  (mackeyInvTensor i j M).comp (colorRestrictionInclusion P (n + 1) i (IndM j M))

/-! #### The two composites -/

/-- `Ψ` on a pure tensor of `EᵢFⱼM`. -/
private theorem mackeyInv_mk (y : (colorRestrictionFunctor P (n + 1) i).obj (IndM j M))
    {c : QuiverHeckeAlgebra P (n + 1 + 1)} {m : M}
    (hy : colorRestrictionInclusion P (n + 1) i _ y =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom c m) :
    mackeyInv i j M y = mackeyInvBilin i j M (IsIdempotentElem.InductionBimodule.mk c) m := by
  rw [mackeyInv, AddMonoidHom.comp_apply, hy, mackeyInvTensor_tmul]

/-- The algebra behind `Ψ (Φ (ψ_x̂ ι(r ⊗ p) ⊗ w)) = ψ_x̂ ι(r ⊗ p) ⊗ w`. -/
private theorem psi_prod_mul_blockMap_mul_blockMap_mul_lastColorIdempotent
    (X : QuiverHeckeAlgebra P (n + 1)) (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1) :
    X * blockMap P n 1 (n + 1) (by omega) ((e fun _ ↦ j) * p) *
        (blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n j) *
          lastColorIdempotent P n j =
      X * concat P n 1 (r ⊗ₜ[k] p) * lastColorIdempotent P n j := by
  have hRL := commute_blockMap_lastColorIdempotent r j
  have hRQ : Commute (blockMap P 0 n (n + 1) (by omega) r) (blockMap P n 1 (n + 1) (by omega) p) :=
    commute_blockMap _ _ (by omega) _ _
  have hQL : Commute (blockMap P n 1 (n + 1) (by omega) p) (lastColorIdempotent P n j) := by
    rw [lastColorIdempotent_def, commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand _ _).eq]
  have hL := (isIdempotentElem_lastColorIdempotent P n j).eq
  rw [concat_tmul, map_mul, ← lastColorIdempotent_def]
  simp only [mul_assoc]
  rw [hL, hRL.eq, hQL.left_comm, ← mul_assoc (lastColorIdempotent P n j), hL, hQL.eq,
    hRL.left_comm, hRQ.eq]

/-- `Ψ ∘ Φ` fixes `ψ_x̂ ι(r ⊗ p) ⊗ w` for an `(n, 1)`-shuffle `x`. -/
private theorem mackeyInv_mackeyHom_tmul_psi_prod_mul_concat (hij : i ≠ j)
    {x : Perm (Fin (n + 1))}
    (hx : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x)
    (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1)
    (w : (colorRestrictionFunctor P n i).obj M) :
    mackeyInv i j M (mackeyHom i j M (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_lastColorIdempotent P n j) (lastColorMap P n j).toRingHom
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p))
        w)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p))
        w := by
  classical
  have h₀ : IsCrossingShuffle n (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) :=
    ⟨x, hx, rfl⟩
  set u₀ : {u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep
      (blockParabolicSet (n + 1) 1) u} :=
    ⟨_, isMinimalCosetRep_blockParabolicSet_finSumPerm_mul_transposition hx⟩
  have hcoords : mackeyCoords n (lastColorIdempotent P (n + 1) i *
      (IsIdempotentElem.InductionBimodule.mk (φ := (lastColorMap P (n + 1) j).toRingHom)
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p)) *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))).val) =
      Pi.single u₀ ((blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) ⊗ₜ[k]
        ((e fun _ ↦ j) * p)) := by
    rw [IsIdempotentElem.InductionBimodule.val_mk, ← mul_assoc,
      lastColorIdempotent_mul_blockMap_mul_concat hij, ← isCrossingShuffle_choose_eq n h₀,
      ← psi_prod_mackeyWord n h₀]
    exact shuffleConcatEquiv_symm_psi_mul_concat _ _ _ u₀ _
  rw [mackeyInv_mk M _ (colorRestrictionInclusion_mackeyHom_tmul M _ w), mackeyInvBilin_apply,
    hcoords, Finset.sum_eq_single u₀ (fun u _ hu ↦ by
      rw [Pi.single_eq_of_ne hu, map_zero, zero_apply]) (by simp),
    Pi.single_eq_same, mackeyInvSummand, dite_eq_left_of_eq_true (eq_true h₀),
    isCrossingShuffle_choose_eq n h₀, mackeyInvPiece, TensorProduct.liftAddHom_tmul,
    mackeyInvAux_apply]
  have hw : colorRestrictionMk (lastColorIdempotent P n i •
      (blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) •
        colorRestrictionInclusion P n i M w)
      (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) = r • w := by
    ext
    rw [colorRestrictionInclusion_colorRestrictionMk, colorRestrictionInclusion_smul, mul_smul,
      lastColorIdempotent_smul_colorRestrictionInclusion, ← mul_smul,
      ← (commute_blockMap_lastColorIdempotent r i).eq, mul_smul,
      lastColorIdempotent_smul_colorRestrictionInclusion]
  have hφ : ((lastColorMap P n j).toRingHom r).val =
      blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n j :=
    val_lastColorMap_apply P n j r
  rw [hw, IsIdempotentElem.Induction.tmul_smul, hφ]
  exact tmul_eq_tmul_of_mul_eq _
    (psi_prod_mul_blockMap_mul_blockMap_mul_lastColorIdempotent _ r p)

open scoped Classical in
/-- **`Ψ ∘ Φ = id`.** -/
private theorem mackeyInv_mackeyHom (hij : i ≠ j)
    (x : IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
      (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M)) :
    mackeyInv i j M (mackeyHom i j M x) = x := by
  induction x using IsIdempotentElem.Induction.induction_on with
  | tmul b w =>
    -- Expand `b` over the `(n, 1)`-shuffle crossings and each coefficient into pure tensors.
    obtain ⟨d, hd⟩ := exists_sum_psi_mul_concat_eq (P := P) (n := n) (m := 1)
      (permCoxeterSystem (n + 1)).reducedWord
      (fun u _ ↦ (permCoxeterSystem _).isReduced_reducedWord u)
      (fun u _ ↦ (permCoxeterSystem _).wordProd_reducedWord u) b
    let T : QuiverHeckeAlgebra P (n + 1) →+ IsIdempotentElem.Induction
        (isIdempotentElem_lastColorIdempotent P n j) (lastColorMap P n j).toRingHom
        ((colorRestrictionFunctor P n i).obj M) :=
      AddMonoidHom.mk' (fun b ↦ IsIdempotentElem.Induction.tmul _ _ b w)
        (fun _ _ ↦ IsIdempotentElem.Induction.add_tmul _ _ _)
    have hT (b) : IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom b w = T b := rfl
    rw [hT, ← hd, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    generalize d x = c
    induction c using TensorProduct.inductionOn with
    | tmul r p => exact mackeyInv_mackeyHom_tmul_psi_prod_mul_concat M hij x.property r p w
    | add c c' hc hc' => simp only [map_add, mul_add, hc, hc']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `Φ` after the inverse piece at a crossing shuffle. -/
private theorem colorRestrictionInclusion_mackeyHom_mackeyInvPiece (hij : i ≠ j)
    {u : Perm (Fin (n + 1 + 1))} (h : IsCrossingShuffle n u)
    (c : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) (m : M) :
    colorRestrictionInclusion P (n + 1) i _ (mackeyHom i j M (mackeyInvPiece i j M h.choose c m)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom (((mackeyWord n u).map psi).prod *
          concat P (n + 1) 1 ((lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * c)) m := by
  induction c using TensorProduct.inductionOn with
  | tmul r p =>
    have hφ : ((lastColorMap P (n + 1) j).toRingHom (lastColorIdempotent P n i * r)).val =
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r) *
          lastColorIdempotent P (n + 1) j :=
      val_lastColorMap_apply P (n + 1) j _
    rw [mackeyInvPiece, TensorProduct.liftAddHom_tmul, mackeyInvAux_apply,
      colorRestrictionInclusion_mackeyHom_tmul, colorRestrictionInclusion_colorRestrictionMk,
      ← mul_smul, IsIdempotentElem.Induction.tmul_smul, hφ,
      blockMap_mul_lastColorIdempotent_mul_psi_mul_blockMap hij, psi_prod_mackeyWord n h]
  | add c c' hc hc' =>
    simp only [map_add, add_apply, mul_add, hc, hc', IsIdempotentElem.Induction.add_tmul]

open scoped Classical in
/-- **`Φ ∘ Ψ = id`.** -/
private theorem mackeyHom_mackeyInv (hij : i ≠ j)
    (y : (colorRestrictionFunctor P (n + 1) i).obj (IndM j M)) :
    mackeyHom i j M (mackeyInv i j M y) = y := by
  ext
  suffices h : ∀ w : IndM j M, colorRestrictionInclusion P (n + 1) i _
      (mackeyHom i j M (mackeyInvTensor i j M w)) = lastColorIdempotent P (n + 1) i • w by
    rw [mackeyInv, AddMonoidHom.comp_apply, h, lastColorIdempotent_smul_colorRestrictionInclusion]
  intro w
  induction w using IsIdempotentElem.Induction.induction_on with
  | tmul c m =>
    set z := lastColorIdempotent P (n + 1) i * (c * lastColorIdempotent P (n + 1) j) with hz
    have hl : lastColorIdempotent P (n + 1) i * z = z := by
      rw [hz, ← mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq]
    have hr : z * lastColorIdempotent P (n + 1) j = z := by
      rw [hz, mul_assoc, mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq]
    let T : QuiverHeckeAlgebra P (n + 1 + 1) →+ IndM j M :=
      AddMonoidHom.mk' (fun c ↦ IsIdempotentElem.Induction.tmul _ _ c m)
        (fun _ _ ↦ IsIdempotentElem.Induction.add_tmul _ _ _)
    have hT (c) : IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom c m = T c := rfl
    rw [mackeyInvTensor_tmul, mackeyInvBilin_apply, IsIdempotentElem.InductionBimodule.val_mk,
      map_sum, map_sum, IsIdempotentElem.Induction.smul_tmul,
      ← IsIdempotentElem.Induction.tmul_mul_self, mul_assoc, ← hz, hT]
    conv_rhs => rw [eq_sum_mackeyCoords z, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨hcross, hzero⟩ := mackeyCoords_of_mem_corner hij hl hr u
    by_cases h : IsCrossingShuffle n u.val
    · rw [mackeyInvSummand, dite_eq_left_of_eq_true (eq_true h),
        colorRestrictionInclusion_mackeyHom_mackeyInvPiece M hij h, hcross h, hT]
    · rw [mackeyInvSummand, dite_eq_right_of_eq_false (eq_false h), hzero h]
      simp only [zero_apply, map_zero, mul_zero]
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw', smul_add]

end Inverse

variable (i j) in
/-- The Mackey map and its inverse, as a linear equivalence `FⱼEᵢM ≃ EᵢFⱼM`. -/
private def mackeyEquiv (hij : i ≠ j) :
    IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) ≃ₗ[
          QuiverHeckeAlgebra P (n + 1)] (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) :=
  { mackeyHom i j M with
    invFun := mackeyInv i j M
    left_inv := mackeyInv_mackeyHom M hij
    right_inv := mackeyHom_mackeyInv M hij }

/-! ### The Mackey isomorphism -/

variable (P n i j) in
/-- **The Mackey isomorphism for distinct colours.** For `i ≠ j` and every `Rₙ₊₁`-module `M`,
`FⱼEᵢM ≅ EᵢFⱼM`: the map `Rₙ₊₁ e(n, j) ⊗_{Rₙ} e(n, i)M → e(n + 1, i)(Rₙ₊₂ e(n + 1, j) ⊗_{Rₙ₊₁} M)`,
`b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`, crossing the new strand of colour `j` with the last strand of
colour `i`, is bijective, naturally in `M`. -/
def colorRestrictionCompColorInductionIso (hij : i ≠ j) :
    colorRestrictionFunctor.{u₁, u₂, v} P n i ⋙ colorInductionFunctor P n j ≅
      colorInductionFunctor.{u₁, u₂, v} P (n + 1) j ⋙ colorRestrictionFunctor P (n + 1) i :=
  NatIso.ofComponents
    (fun M ↦ (mackeyEquiv (M := M) i j hij).toModuleIso)
    (fun {M M'} f ↦ ModuleCat.hom_ext (IsIdempotentElem.Induction.hom_ext fun w ↦ by
      refine colorRestriction_ext ?_
      -- Composites of module homomorphisms act by composition, and the components of the
      -- isomorphism act by the Mackey map.
      change colorRestrictionInclusion P (n + 1) i (IndM j M') (mackeyHom i j M'
          (((colorInductionFunctor P n j).map ((colorRestrictionFunctor P n i).map f)).hom
            (IsIdempotentElem.Induction.tmul _ _ 1 w))) =
        colorRestrictionInclusion P (n + 1) i (IndM j M')
          (((colorRestrictionFunctor P (n + 1) i).map
            ((colorInductionFunctor P (n + 1) j).map f)).hom
              (mackeyHom i j M (IsIdempotentElem.Induction.tmul _ _ 1 w)))
      rw [IsIdempotentElem.Induction.functor_map_tmul, colorRestrictionInclusion_mackeyHom_tmul,
        colorRestrictionInclusion_map]
      exact (((colorRestrictionInclusion_map ((colorInductionFunctor P (n + 1) j).map f) _).trans
        (congrArg _ (colorRestrictionInclusion_mackeyHom_tmul M 1 w))).trans
          (IsIdempotentElem.Induction.functor_map_tmul _ _ _ _ _)).symm))

/-- **The Mackey isomorphism on pure tensors.** `b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`, where `b ∈ Rₙ₊₁` is
placed on the first `n + 1` strands of `Rₙ₊₂`. -/
theorem colorRestrictionInclusion_colorRestrictionCompColorInductionIso_hom_app_tmul
    (hij : i ≠ j)
    (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) (b : QuiverHeckeAlgebra P (n + 1))
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i ((colorInductionFunctor P (n + 1) j).obj M)
        (((colorRestrictionCompColorInductionIso P n i j hij).hom.app M).hom
          (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
            (lastColorMap P n j).toRingHom b v)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) b *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))
        (colorRestrictionInclusion P n i M v) :=
  colorRestrictionInclusion_mackeyHom_tmul M b v

end Mackey

end TauCeti.KLR.QuiverHeckeAlgebra
