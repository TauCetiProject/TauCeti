/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial
public import TauCeti.RepresentationTheory.KLR.Spanning

/-!
# Polynomial finiteness of the cyclotomic resolution terms

Impose the cyclotomic relations on a consecutive block of `n` out of `n + 1` strands.
The resulting partial quotient is finitely generated over the polynomial ring over the
opposite cyclotomic block algebra, with the variable acting by the remaining dot.
For any choice of reduced expressions, the images of the reduced crossing words times
sequence idempotents generate this module. This applies to both presenting terms `K₀`
and `K₁` of cyclotomic induction.

The assertion uses spanning, without assuming the basis theorem or projectivity.
It holds over any commutative coefficient ring and for all parameters, including when
the cyclotomic quotient vanishes.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11), for the polynomial module structures
  on the presenting terms.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (a n : ℕ) (h : a + n ≤ n + 1) {b : ℕ} (hb : b + 1 ≤ n + 1)
  (hab : a + n ≤ b ∨ b + 1 ≤ a)

private theorem mk_smul_mem :
    let _ := polynomialModule P Λ a n (n + 1) h hb hab
    ∀ (S : Submodule
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n (n + 1) h))
    (x : QuiverHeckeAlgebra P (n + 1)) (_hx : mk P Λ a n (n + 1) h x ∈ S) (c : k),
    mk P Λ a n (n + 1) h (c • x) ∈ S := by
  dsimp only
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  intro S x hx c
  have hs := S.smul_mem (C (MulOpposite.op
    (CyclotomicQuiverHeckeAlgebra.mkAlgHom (algebraMap k _ c)))) hx
  rw [polynomialModule_smul, polynomialRightAction_C, rightAction_mkAlgHom_mk,
    AlgHom.commutes, ← Algebra.commutes c x, ← Algebra.smul_def] at hs
  exact hs

private theorem mk_mul_y_mem :
    let _ := polynomialModule P Λ a n (n + 1) h hb hab
    ∀ (S : Submodule
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n (n + 1) h))
    (x : QuiverHeckeAlgebra P (n + 1)) (_hx : mk P Λ a n (n + 1) h x ∈ S)
    (r : Fin (n + 1)), mk P Λ a n (n + 1) h (x * y r) ∈ S := by
  dsimp only
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  intro S x hx r
  by_cases hr : (r : ℕ) = b
  · have hs := S.smul_mem X hx
    have hrs : (⟨b + (0 : Fin 1).val, by omega⟩ : Fin (n + 1)) = r :=
      Fin.ext (by simp; omega)
    simpa only [polynomialModule_smul, polynomialRightAction_X, disjointBlockRight_mk,
      blockMap_y, hrs] using hs
  · have har : a ≤ r := by rcases hab with hab | hab <;> omega
    have hrn : (r : ℕ) < a + n := by rcases hab with hab | hab <;> omega
    let s : Fin n := ⟨r - a, by omega⟩
    have hs := S.smul_mem (C (MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y s)))) hx
    have hrs : (⟨a + (s : ℕ), by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp [s]; omega)
    simpa only [polynomialModule_smul, polynomialRightAction_C,
      rightAction_mkAlgHom_mk, blockMap_y, hrs] using hs

private theorem mk_mul_orderedProdEval_mem :
    let _ := polynomialModule P Λ a n (n + 1) h hb hab
    ∀ (S : Submodule
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n (n + 1) h))
    (x : QuiverHeckeAlgebra P (n + 1)) (_hx : mk P Λ a n (n + 1) h x ∈ S)
    (p : MvPolynomial (Fin (n + 1)) k),
    mk P Λ a n (n + 1) h (x * orderedProdEval y p) ∈ S := by
  dsimp only
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  intro S x hx p
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [orderedProdEval_C, ← Algebra.commutes c x, ← Algebra.smul_def]
    exact mk_smul_mem P Λ a n h hb hab S x hx c
  | add p q hp hq =>
    simpa only [map_add, mul_add] using S.add_mem hp hq
  | mul_X p r hp =>
    rw [orderedProdEval_y_mul, orderedProdEval_X, ← mul_assoc]
    exact mk_mul_y_mem P Λ a n h hb hab S _ hp r

/-- Reduced crossing words times sequence idempotents span a partial cyclotomic quotient
on `n + 1` strands over polynomial scalars from its `n`-strand block and the remaining dot.
The block can be either the initial or the final `n` strands. -/
theorem span_psi_mul_e_polynomial_eq_top
    (ω : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1 - 1)))
    (hω : ∀ w, (permCoxeterSystem (n + 1)).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem (n + 1)).wordProd (ω w) = w) :
    let _ := polynomialModule P Λ a n (n + 1) h hb hab
    Submodule.span (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (Set.range fun wi : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → I) =>
        mk P Λ a n (n + 1) h (((ω wi.1).map psi).prod * e wi.2)) = ⊤ := by
  dsimp only
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  classical
  let S := Submodule.span (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (Set.range fun wi : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → I) =>
      mk P Λ a n (n + 1) h (((ω wi.1).map psi).prod * e wi.2))
  let T : Submodule k (QuiverHeckeAlgebra P (n + 1)) :=
    { carrier := {x | mk P Λ a n (n + 1) h x ∈ S}
      zero_mem' := by simp
      add_mem' := fun hx hy => by
        -- Expose the preimage carrier so additivity of the quotient map applies.
        change mk P Λ a n (n + 1) h (_ + _) ∈ S
        rw [map_add]
        exact S.add_mem hx hy
      smul_mem' := fun c x hx => mk_smul_mem P Λ a n h hb hab S x hx c }
  have ht : T = ⊤ := by
    apply top_unique
    rw [← span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω hprod]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, d, i⟩, rfl⟩
    have hx : mk P Λ a n (n + 1) h (((ω w).map psi).prod * e i) ∈ S :=
      Submodule.subset_span ⟨(w, i), rfl⟩
    have hp := mk_mul_orderedProdEval_mem P Λ a n h hb hab S _ hx
      (MvPolynomial.monomial d (1 : k))
    -- Membership in the preimage submodule is membership of the quotient class.
    change mk P Λ a n (n + 1) h _ ∈ S
    simpa only [mul_assoc, (commute_e_orderedProdEval_y i _).eq] using hp
  apply top_unique
  intro v _
  obtain ⟨x, rfl⟩ := mk_surjective P Λ a n (n + 1) h v
  have hx : x ∈ T := ht ▸ Submodule.mem_top
  exact hx

/-- Both cyclotomic induction presenting terms are finite modules over the polynomial ring
in the extra dot with coefficients in the opposite smaller cyclotomic algebra. -/
theorem finite_polynomialModule :
    let _ := polynomialModule P Λ a n (n + 1) h hb hab
    Module.Finite (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n (n + 1) h) := by
  dsimp only
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  classical
  choose ω hω hprod using (permCoxeterSystem (n + 1)).exists_isReduced
  apply Module.Finite.of_fg_top
  rw [← span_psi_mul_e_polynomial_eq_top P Λ a n h hb hab ω hω (fun w => (hprod w).symm)]
  exact Submodule.fg_span (Set.finite_range _)

end TauCeti.KLR.BlockCyclotomicModule
