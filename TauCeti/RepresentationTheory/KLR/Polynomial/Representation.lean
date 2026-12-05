/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.RepresentationTheory.KLR.Polynomial.Relations
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import Mathlib.Algebra.Algebra.Tower

import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.FinCases

/-!
# The polynomial representation of the quiver Hecke algebra

The finite-colour quiver Hecke algebra `QuiverHeckeAlgebra P n` acts on the family of
polynomial rings `k[y₁, …, yₙ] e(i)`, one for each colour sequence `i`, represented as
functions `(Fin n → I) → MvPolynomial (Fin n) k`. The idempotent `e(i)` projects onto the
summand of `i`, the dot `yᵣ` multiplies every summand by the variable `Xᵣ`, and the crossing
`ψᵣ` sends the summand of `i` to the summand of `sᵣi`. There `ψᵣ` acts by minus the Demazure
operator when `iᵣ = iᵣ₊₁`, and by `F iᵣ iᵣ₊₁ (yᵣ₊₁, yᵣ) sᵣ` otherwise.

Here `F` is any family of factors with `F i j (u, v) F j i (v, u) = Q i j (u, v)` for distinct
colours, for instance the ordered factors `TauCeti.KLR.Parameters.crossingFactor` of a linear
order on the colours; over a finite colour set such factors always exist. The representation
is defined over every commutative coefficient ring, for parameters that need not be homogeneous.

The dot generators commute, so evaluation of polynomials at the dots gives an algebra map
`QuiverHeckeAlgebra.polynomialMap`. Through the representation, `p ↦ polynomialMap p * e(i)` is
injective for every colour sequence `i`: each polynomial ring `k[y]e(i)` embeds in the quiver
Hecke algebra. In particular every sequence idempotent is nonzero over a nonzero ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3 (the polynomial
  representation).
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3. The same-colour crossing here is minus their divided difference.
* The dot evaluation follows `TauCeti.NilHeckeAlgebra.polynomialMap`.
-/

public section

noncomputable section

open _root_.MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [CommRing k]

section Operators

variable {n : ℕ}

private theorem strand_mk (r : Fin (n - 1)) (h : (r : ℕ) < n) :
    (⟨r, h⟩ : Fin n) = strand r :=
  Fin.ext (by simp)

private theorem strandSucc_mk (r : Fin (n - 1)) (h : (r : ℕ) + 1 < n) :
    (⟨r + 1, h⟩ : Fin n) = strandSucc r :=
  Fin.ext (by simp)

/-- Ordered evaluation at componentwise dot multiplications is multiplication by the renamed
polynomial. -/
private theorem orderedProdEval_lsmul_X {m : ℕ} (v : Fin m → Fin n)
    (x : Fin m → Module.End k ((Fin n → I) → MvPolynomial (Fin n) k))
    (hx : ∀ t, x t = Algebra.lsmul k k _ (X (v t) : MvPolynomial (Fin n) k))
    (q : MvPolynomial (Fin m) k) :
    orderedProdEval x q =
      Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k) (rename v q) := by
  rw [rename_eq_aeval, ← orderedProdEval_eq_aeval, AlgHom.map_orderedProdEval, funext hx,
    Function.comp_def, Function.comp_def]

private theorem lsmul_single (q : MvPolynomial (Fin n) k) [DecidableEq I] (i : Fin n → I)
    (p : MvPolynomial (Fin n) k) :
    Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k) q (Pi.single i p) =
      Pi.single i (q * p) := by
  rw [Algebra.lsmul_apply, ← Pi.single_smul, smul_eq_mul]

variable [DecidableEq I]

/-- Projection onto the polynomial summand of a colour sequence. -/
private def idempotentOp (i : Fin n → I) :
    Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  LinearMap.single k (fun _ ↦ MvPolynomial (Fin n) k) i ∘ₗ LinearMap.proj i

/-- The crossing operator: the target summand `j` receives the crossing of the source summand
`j ∘ sᵣ`, whose colours on the two strands are `j (r + 1)` and `j r`. -/
private def crossingOp (F : I → I → MvPolynomial (Fin 2) k) (r : Fin (n - 1)) :
    Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  LinearMap.pi fun j ↦ polynomialCrossing F (j (strandSucc r)) (j (strand r))
    (strand_ne_strandSucc r) ∘ₗ LinearMap.proj (j ∘ transposition r)

private theorem idempotentOp_single (i j : Fin n → I) (p : MvPolynomial (Fin n) k) :
    idempotentOp i (Pi.single j p) = if j = i then Pi.single j p else 0 := by
  by_cases h : j = i
  · subst h
    simp [idempotentOp]
  · simp [idempotentOp, h]

private theorem crossingOp_single (F : I → I → MvPolynomial (Fin 2) k) (r : Fin (n - 1))
    (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    crossingOp F r (Pi.single i p) = Pi.single (i ∘ transposition r)
      (polynomialCrossing F (i (strand r)) (i (strandSucc r)) (strand_ne_strandSucc r) p) := by
  funext j
  by_cases h : j = i ∘ transposition r
  · subst h
    simp [crossingOp, Function.comp_assoc, ← Equiv.Perm.coe_mul]
  · have h' : j ∘ transposition r ≠ i := fun h' ↦ h (by
      rw [← h', Function.comp_assoc, ← Equiv.Perm.coe_mul, transposition_mul_self,
        Equiv.Perm.coe_one, Function.comp_id])
    simp [crossingOp, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- To compare two operators after the projection onto one summand, it suffices to compare
them on that summand. -/
private theorem mul_idempotentOp_eq [Finite I]
    {f g : Module.End k ((Fin n → I) → MvPolynomial (Fin n) k)}
    (i : Fin n → I) (h : ∀ p, f (Pi.single i p) = g (Pi.single i p)) :
    f * idempotentOp i = g * idempotentOp i := by
  apply LinearMap.pi_ext
  intro j p
  simp only [mul_apply_eq_comp, idempotentOp_single]
  split_ifs with hj
  · subst hj
    exact h p
  · simp

end Operators

variable [DecidableEq I] {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)
  (F : I → I → MvPolynomial (Fin 2) k)
  (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)

private theorem idempotentOp_mul_idempotentOp [Finite I] (i j : Fin n → I) :
    idempotentOp (k := k) i * idempotentOp j = if i = j then idempotentOp i else 0 := by
  apply LinearMap.pi_ext
  intro l p
  rcases eq_or_ne l j with rfl | hlj
  · rcases eq_or_ne l i with rfl | hli
    · simp [idempotentOp_single]
    · simp [idempotentOp_single, hli, Ne.symm hli]
  · by_cases hij : i = j
    · subst hij
      simp [idempotentOp_single, hlj]
    · simp [idempotentOp_single, hlj, hij]

/-- Moving the right dot through a crossing, on the summand of `i`. -/
private theorem crossingOp_mul_dot_mul_idempotentOp [Finite I] (r : Fin (n - 1))
    (i : Fin n → I) :
    crossingOp F r * Algebra.lsmul k k _ (X (strandSucc r) : MvPolynomial (Fin n) k) *
        idempotentOp i =
      (Algebra.lsmul k k _ (X (strand r) : MvPolynomial (Fin n) k) * crossingOp F r +
        if i (strand r) = i (strandSucc r) then 1 else 0) * idempotentOp i := by
  apply mul_idempotentOp_eq
  intro p
  simp only [mul_apply_eq_comp, LinearMap.add_apply, lsmul_single, crossingOp_single,
    polynomialCrossing_X_right_mul]
  by_cases h : i (strand r) = i (strandSucc r)
  · have hi : i ∘ Equiv.swap (strand r) (strandSucc r) = i :=
      funext (Equiv.apply_swap_eq_self h)
    rw [transposition_eq_swap, hi]
    simp [h, Pi.single_add]
  · simp [h]

/-- Moving a crossing through the right dot, on the summand of `i`. -/
private theorem dot_mul_crossingOp_mul_idempotentOp [Finite I] (r : Fin (n - 1))
    (i : Fin n → I) :
    Algebra.lsmul k k _ (X (strandSucc r) : MvPolynomial (Fin n) k) * crossingOp F r *
        idempotentOp i =
      (crossingOp F r * Algebra.lsmul k k _ (X (strand r) : MvPolynomial (Fin n) k) +
        if i (strand r) = i (strandSucc r) then 1 else 0) * idempotentOp i := by
  apply mul_idempotentOp_eq
  intro p
  simp only [mul_apply_eq_comp, LinearMap.add_apply, lsmul_single, crossingOp_single,
    polynomialCrossing_X_left_mul]
  by_cases h : i (strand r) = i (strandSucc r)
  · have hi : i ∘ Equiv.swap (strand r) (strandSucc r) = i :=
      funext (Equiv.apply_swap_eq_self h)
    rw [transposition_eq_swap, hi]
    simp [h, Pi.single_sub]
  · simp [h]

include hF in
/-- A squared crossing multiplies the summand of `i` by `Q` of its two crossed colours. -/
private theorem crossingOp_mul_crossingOp_mul_idempotentOp [Finite I] (r : Fin (n - 1))
    (i : Fin n → I) :
    crossingOp F r * crossingOp F r * idempotentOp i =
      Algebra.lsmul k k _ (rename ![strand r, strandSucc r] (P.Q (i (strand r))
        (i (strandSucc r)))) * idempotentOp i := by
  apply mul_idempotentOp_eq
  intro p
  have hc := LinearMap.congr_fun (polynomialCrossing_comp F (i (strand r)) (i (strandSucc r))
    (strand_ne_strandSucc r) P.Q (P.Q_self _) (hF _ _)) p
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hc
  simp [mul_apply_eq_comp, crossingOp_single, lsmul_single, Function.comp_assoc,
    ← Equiv.Perm.coe_mul, hc]

/-- Crossings on disjoint pairs of strands commute on every summand. -/
private theorem crossingOp_comm [Finite I] {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s) :
    crossingOp (k := k) F r * crossingOp F s = crossingOp F s * crossingOp F r := by
  apply LinearMap.pi_ext
  intro i p
  have hac : strand r ≠ strand s := fun h' ↦ by simp [Fin.ext_iff] at h'; omega
  have had : strand r ≠ strandSucc s := fun h' ↦ by simp [Fin.ext_iff] at h'; omega
  have hbc : strandSucc r ≠ strand s := fun h' ↦ by simp [Fin.ext_iff] at h'; omega
  have hbd : strandSucc r ≠ strandSucc s := fun h' ↦ by simp [Fin.ext_iff] at h'; omega
  have hperm :
      (i ∘ transposition s) ∘ transposition r = (i ∘ transposition r) ∘ transposition s := by
    simp only [Function.comp_assoc, ← Equiv.Perm.coe_mul,
      transposition_mul_transposition_comm (.inl h)]
  simp only [mul_apply_eq_comp, crossingOp_single, hperm]
  congr 1
  simp only [Function.comp_apply, transposition_eq_swap,
    Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun
    (polynomialCrossing_comm F _ _ (strand_ne_strandSucc r) (strand_ne_strandSucc s)
      hac had hbc hbd (i (strand s)) (i (strandSucc s))).eq p

include hF in
/-- The braid defect of the crossing operators on one summand. -/
private theorem crossingOp_braid_single {r s : Fin (n - 1)} (hrs : (r : ℕ) + 1 = s)
    (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    (crossingOp F s * crossingOp F r * crossingOp F s -
        crossingOp F r * crossingOp F s * crossingOp F r) (Pi.single i p) =
      if i (strand r) = i (strandSucc s) then
        Pi.single i (rename ![strand r, strandSucc s, strand s]
          (P.braidPolynomial (i (strand r)) (i (strand s))) * p)
      else 0 := by
  have hb : strand s = strandSucc r := strand_eq_strandSucc_of_succ hrs
  have hac : strand r ≠ strandSucc s := strand_ne_strandSucc_of_succ hrs
  have hab := strand_ne_strandSucc r
  have hbc : strandSucc r ≠ strandSucc s := hb ▸ strand_ne_strandSucc s
  have hperm : ((i ∘ transposition r) ∘ transposition s) ∘ transposition r =
      ((i ∘ transposition s) ∘ transposition r) ∘ transposition s := by
    funext x
    simpa [Equiv.Perm.mul_apply] using
      congrArg (fun w : Equiv.Perm (Fin n) ↦ i (w x)) (transposition_braid (.inl hrs))
  have hswap : ((i ∘ transposition s) ∘ transposition r) ∘ transposition s =
      i ∘ Equiv.swap (strandSucc s) (strand r) := by
    funext x
    simpa [transposition_eq_swap, hb, Equiv.Perm.mul_apply] using
      congrArg (fun w : Equiv.Perm (Fin n) ↦ i (w x)) (Equiv.swap_mul_swap_mul_swap hab hac)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, crossingOp_single, hperm, hswap,
    ← Pi.single_sub]
  simp only [Function.comp_apply, transposition_eq_swap, hb, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  rw [polynomialCrossing_braid hab hbc hac F P.Q hF]
  by_cases h₁ : i (strand r) = i (strandSucc s)
  · have hi : i ∘ Equiv.swap (strandSucc s) (strand r) = i :=
      funext (Equiv.apply_swap_eq_self h₁.symm)
    rw [hi, ite_eq_left h₁]
    by_cases h₂ : i (strand r) = i (strandSucc r)
    · rw [ite_eq_right fun h ↦ h.2 h₂, h₂, P.braidPolynomial_self, map_zero,
        zero_mul]
    · rw [ite_eq_left ⟨h₁, h₂⟩, P.braidPolynomial_def]
  · rw [ite_eq_right fun h ↦ h₁ h.1, ite_eq_right h₁,
      Pi.single_zero]

variable [Fintype I]

include hF in
/-- The polynomial operators satisfy the quiver Hecke relations. -/
private theorem polynomialRelations :
    Relations (P := P) (idempotentOp (k := k) (n := n))
      (fun r ↦ Algebra.lsmul k k _ (X r : MvPolynomial (Fin n) k)) (crossingOp F) where
  idempotents := idempotentOp_mul_idempotentOp n
  sum_idempotents := by
    apply LinearMap.pi_ext
    intro l p
    simp [LinearMap.sum_apply, idempotentOp_single]
  dot_idempotent r i := by
    apply LinearMap.pi_ext
    intro j p
    by_cases h : j = i <;> simp [idempotentOp_single, lsmul_single, h]
  crossing_idempotent r i := by
    rw [strand_mk, strandSucc_mk, ← transposition_eq_swap]
    apply LinearMap.pi_ext
    intro j p
    by_cases h : j = i
    · subst h
      simp [crossingOp_single, idempotentOp_single]
    · have h' : j ∘ transposition r ≠ i ∘ transposition r :=
        fun h' ↦ h ((transposition r).surjective.injective_comp_right h')
      simp [crossingOp_single, idempotentOp_single, h, h']
  dots r s := by
    rw [← map_mul, ← map_mul, mul_comm]
  distant_dot r s h₀ h₁ := by
    apply LinearMap.pi_ext
    intro i p
    have ha : s ≠ strand r := fun h ↦ h₀ (by simp [h])
    have hb : s ≠ strandSucc r := fun h ↦ h₁ (by simp [h])
    simp [crossingOp_single, lsmul_single, polynomialCrossing_X_mul_of_ne F _ _ _ ha hb]
  distant_crossing h := crossingOp_comm n F h
  psi_mul_y r i := by
    rw [strand_mk, strandSucc_mk]
    exact crossingOp_mul_dot_mul_idempotentOp n F r i
  y_mul_psi r i := by
    rw [strand_mk, strandSucc_mk]
    exact dot_mul_crossingOp_mul_idempotentOp n F r i
  quadratic r i := by
    rw [strand_mk, strandSucc_mk, orderedProdEval_lsmul_X ![strand r, strandSucc r] _
      (by simp [Fin.forall_fin_two])]
    exact crossingOp_mul_crossingOp_mul_idempotentOp P n F hF r i
  braid {r s} hrs i := by
    simp only [strand_mk, strandSucc_mk]
    rw [← ite_zero_mul, orderedProdEval_lsmul_X ![strand r, strandSucc s, strand s] _
      (by simp [Fin.forall_fin_succ])]
    apply mul_idempotentOp_eq
    intro p
    rw [crossingOp_braid_single P n F hF hrs]
    split_ifs <;> simp [lsmul_single]

/-- The polynomial representation of the quiver Hecke algebra on the polynomial rings
`k[y₁, …, yₙ] e(i)` indexed by colour sequences. The idempotent `e(i)` projects onto the summand
of `i`, the dot `yᵣ` multiplies by `Xᵣ`, and the crossing `ψᵣ` maps the summand of `i` to the
summand of `sᵣi` by `TauCeti.KLR.polynomialCrossing F`. The crossing factors `F` are any family
with `F i j (u, v) F j i (v, u) = Q i j (u, v)` for distinct colours. -/
def polynomialRepresentation :
    QuiverHeckeAlgebra P n →ₐ[k] Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  lift _ _ _ (polynomialRelations P n F hF)

/-- A sequence idempotent projects onto the summand of its sequence. -/
@[simp]
theorem polynomialRepresentation_e_apply (i : Fin n → I)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (e i) f = Pi.single i (f i) := by
  simp [polynomialRepresentation, idempotentOp]

/-- A dot multiplies every summand by the variable of its strand. -/
@[simp]
theorem polynomialRepresentation_y_apply (r : Fin n)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (y r) f = (X r : MvPolynomial (Fin n) k) • f := by
  simp [polynomialRepresentation, Algebra.lsmul_apply]

/-- The summand `j` of the image of a crossing is the crossing applied to the summand `j ∘ sᵣ`,
whose colours on the two crossed strands are `j (r + 1)` and `j r`. -/
@[simp]
theorem polynomialRepresentation_psi_apply (r : Fin (n - 1))
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (j : Fin n → I) :
    polynomialRepresentation P n F hF (psi r) f j =
      polynomialCrossing F (j (strandSucc r)) (j (strand r)) (strand_ne_strandSucc r)
        (f (j ∘ transposition r)) := by
  simp [polynomialRepresentation, crossingOp]

/-- A crossing sends the summand of `i` to the summand of `i ∘ sᵣ` by the polynomial crossing
of the two colours of `i` on the crossed strands. -/
@[simp]
theorem polynomialRepresentation_psi_single (r : Fin (n - 1)) (i : Fin n → I)
    (p : MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (psi r) (Pi.single i p) =
      Pi.single (i ∘ transposition r)
        (polynomialCrossing F (i (strand r)) (i (strandSucc r)) (strand_ne_strandSucc r) p) := by
  rw [polynomialRepresentation, lift_psi, crossingOp_single]

open scoped IsMulCommutative in
/-- Evaluation of polynomials at the dot generators, which commute. -/
def polynomialMap : MvPolynomial (Fin n) k →ₐ[k] QuiverHeckeAlgebra P n := by
  let S := Algebra.adjoin k (Set.range (y (P := P) (n := n)))
  haveI : IsMulCommutative S := Algebra.isMulCommutative_adjoin k <| by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ _
    exact commute_y r s
  exact S.val.comp (MvPolynomial.aeval fun r ↦
    (⟨y r, Algebra.subset_adjoin (Set.mem_range_self r)⟩ : S))

/-- Evaluation at dots sends each variable to the dot on its strand. -/
@[simp]
theorem polynomialMap_X (r : Fin n) : polynomialMap P n (X r) = y r := by
  simp [polynomialMap]

/-- The image of dot evaluation is the subalgebra generated by the dots. -/
theorem range_polynomialMap :
    (polynomialMap P n).range = Algebra.adjoin k (Set.range (y (P := P) (n := n))) := by
  have hy : y (P := P) (n := n) = polynomialMap P n ∘ X := by
    funext r
    simp
  rw [hy, Set.range_comp, Algebra.adjoin_image_eq_range _ MvPolynomial.adjoin_range_X]

/-- Polynomials in the dots commute with the sequence idempotents. -/
theorem commute_polynomialMap_e (p : MvPolynomial (Fin n) k) (i : Fin n → I) :
    Commute (polynomialMap P n p) (e i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.commute_algebraMap_left a _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | mul_X p r hp =>
    rw [map_mul, polynomialMap_X]
    exact hp.mul_left (commute_y_e r i)

/-- Under the polynomial representation, a polynomial in the dots acts on every summand by
multiplication. -/
theorem polynomialRepresentation_comp_polynomialMap :
    (polynomialRepresentation P n F hF).comp (polynomialMap P n) =
      Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k) := by
  apply MvPolynomial.algHom_ext
  intro r
  apply LinearMap.ext
  intro f
  simp [Algebra.lsmul_apply]

/-- A polynomial in the dots acts on every summand by multiplication. -/
@[simp]
theorem polynomialRepresentation_polynomialMap_apply (p : MvPolynomial (Fin n) k)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (polynomialMap P n p) f = p • f :=
  LinearMap.congr_fun
    (DFunLike.congr_fun (polynomialRepresentation_comp_polynomialMap P n F hF) p) f

/-- The polynomial ring `k[y] e(i)` embeds in the quiver Hecke algebra: right multiplication of
dot polynomials by a sequence idempotent is injective. -/
theorem polynomialMap_mul_e_injective (i : Fin n → I) :
    Function.Injective fun p ↦ polynomialMap P n p * e i := by
  obtain ⟨F, hF⟩ := P.exists_mul_rename_swap_eq_Q
  intro p q h
  simpa using congrArg (fun a ↦ polynomialRepresentation P n F hF a (Pi.single i 1) i) h

/-- Evaluation at the dots is injective whenever there is a colour sequence of length `n`. -/
theorem polynomialMap_injective [Nonempty (Fin n → I)] :
    Function.Injective (polynomialMap P n) := by
  intro p q h
  obtain ⟨i⟩ := ‹Nonempty (Fin n → I)›
  exact polynomialMap_mul_e_injective P n i (congrArg (· * e i) h)

/-- Over a nonzero coefficient ring, every sequence idempotent is nonzero. -/
theorem e_ne_zero [Nontrivial k] (i : Fin n → I) : e (P := P) i ≠ 0 := by
  intro h
  exact one_ne_zero (polynomialMap_mul_e_injective P n i (a₁ := 1) (a₂ := 0) (by simp [h]))

/-- Over a nonzero coefficient ring, the quiver Hecke algebra is nonzero whenever there is a
colour sequence of length `n`. -/
instance [Nontrivial k] [Nonempty (Fin n → I)] : Nontrivial (QuiverHeckeAlgebra P n) :=
  (polynomialMap_injective P n).nontrivial

end TauCeti.KLR.QuiverHeckeAlgebra
