/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Scalars
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.RepresentationTheory.KLR.Polynomial.Relations
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Algebra.Tower

import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Pi.Swap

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
order on the colours; such factors always exist. The representation is defined over every
commutative coefficient ring, for parameters that need not be homogeneous.

Polynomials in the dots act on every summand by multiplication. In particular, each
polynomial ring `k[y]e(i)` embeds in the quiver Hecke algebra, and every sequence idempotent
is nonzero over a nonzero ring.

## References

* The representation construction adapts the Tau Ceti contributors’ formalization in
  https://github.com/TauCetiProject/TauCeti/pull/53911.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3 (the polynomial
  representation).
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3. The same-colour crossing here is minus their divided difference.
-/

public section

noncomputable section

open _root_.MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [CommRing k]

section Operators

variable {n : ℕ}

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

/-- Moving the right dot through a crossing, on the summand of `i`. -/
private theorem crossingOp_mul_dot_mul_idempotentOp [Finite I] (r : Fin (n - 1))
    (i : Fin n → I) :
    crossingOp F r * Algebra.lsmul k k _ (X (strandSucc r) : MvPolynomial (Fin n) k) *
        idempotentOp i =
      (Algebra.lsmul k k _ (X (strand r) : MvPolynomial (Fin n) k) * crossingOp F r +
        if i (strand r) = i (strandSucc r) then 1 else 0) * idempotentOp i := by
  apply mul_idempotentOp_eq
  intro p
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Algebra.lsmul_apply,
    ← Pi.single_smul, smul_eq_mul, crossingOp_single,
    polynomialCrossing_X_right_mul]
  by_cases h : i (strand r) = i (strandSucc r)
  · simp [h, transposition_eq_swap, comp_swap_eq_self_iff.mpr h, Pi.single_add]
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
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Algebra.lsmul_apply,
    ← Pi.single_smul, smul_eq_mul, crossingOp_single,
    polynomialCrossing_X_left_mul]
  by_cases h : i (strand r) = i (strandSucc r)
  · simp [h, transposition_eq_swap, comp_swap_eq_self_iff.mpr h, Pi.single_sub]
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
  simp [mul_apply_eq_comp, crossingOp_single, Algebra.lsmul_apply, ← Pi.single_smul,
    smul_eq_mul, Function.comp_assoc,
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
  · rw [comp_swap_eq_self_iff.mpr h₁.symm, ite_eq_left h₁]
    by_cases h₂ : i (strand r) = i (strandSucc r)
    · rw [ite_eq_right fun h ↦ h.2 h₂, h₂, P.braidPolynomial_self, map_zero,
        zero_mul]
    · rw [ite_eq_left ⟨h₁, h₂⟩, P.braidPolynomial_def]
  · rw [ite_eq_right fun h ↦ h₁ h.1, ite_eq_right h₁,
      Pi.single_zero]

variable [Fintype I]

include hF in
/-- The polynomial operators satisfy the quiver Hecke relations. -/
-- Each field checks a separate defining relation; the substantial crossing proofs
-- are factored out above, leaving the presentation assembled in one record.
private theorem polynomialRelations :
    Relations (P := P) (idempotentOp (k := k) (n := n))
      (fun r ↦ Algebra.lsmul k k _ (X r : MvPolynomial (Fin n) k)) (crossingOp F) where
  idempotents i j := by
    simpa only [idempotentOp] using
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj k
        (fun _ : Fin n → I ↦ MvPolynomial (Fin n) k)).toOrthogonalIdempotents.mul_eq i j
  sum_idempotents := by
    simpa only [idempotentOp] using
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj k
        (fun _ : Fin n → I ↦ MvPolynomial (Fin n) k)).complete
  dot_idempotent r i := by
    have hdot : Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k)
        (X r : MvPolynomial (Fin n) k) =
        LinearMap.piMap (fun _ : Fin n → I ↦
          Algebra.lsmul k k (MvPolynomial (Fin n) k) (X r : MvPolynomial (Fin n) k)) :=
      LinearMap.lsmul_restrictScalars_piMap (R := k)
        (M := fun _ : Fin n → I ↦ MvPolynomial (Fin n) k) (X r)
    simpa only [idempotentOp, hdot] using
      (LinearMap.commute_single_comp_proj_piMap
        (fun _ : Fin n → I ↦ Algebra.lsmul k k (MvPolynomial (Fin n) k) (X r)) i).symm.eq
  crossing_idempotent r i := by
    rw [mk_eq_strand, mk_eq_strandSucc, ← transposition_eq_swap]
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
    simp [crossingOp_single, Algebra.lsmul_apply, ← Pi.single_smul, smul_eq_mul,
      polynomialCrossing_X_mul_of_ne F _ _ _ ha hb]
  distant_crossing h := crossingOp_comm n F h
  psi_mul_y r i := by
    rw [mk_eq_strand, mk_eq_strandSucc]
    exact crossingOp_mul_dot_mul_idempotentOp n F r i
  y_mul_psi r i := by
    rw [mk_eq_strand, mk_eq_strandSucc]
    exact dot_mul_crossingOp_mul_idempotentOp n F r i
  quadratic r i := by
    rw [mk_eq_strand, mk_eq_strandSucc, ← AlgHom.map_orderedProdEval_vec2, orderedProdEval_eq_aeval]
    simpa only [rename_eq_aeval, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq] using
      crossingOp_mul_crossingOp_mul_idempotentOp P n F hF r i
  braid {r s} hrs i := by
    simp only [mk_eq_strand, mk_eq_strandSucc]
    rw [← ite_zero_mul, ← AlgHom.map_orderedProdEval_vec3, orderedProdEval_eq_aeval]
    apply mul_idempotentOp_eq
    intro p
    have hc := crossingOp_braid_single P n F hF hrs i p
    simp only [rename_eq_aeval, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq] at hc
    rw [hc]
    split_ifs <;> simp [Algebra.lsmul_apply, ← Pi.single_smul, smul_eq_mul]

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

/-- A polynomial in the dots acts on every polynomial summand by multiplication. -/
@[simp]
theorem polynomialRepresentation_orderedProdEval_y_apply (p : MvPolynomial (Fin n) k)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (orderedProdEval y p) f = p • f := by
  have h (r : Fin n) : polynomialRepresentation P n F hF (y r) =
      Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k)
        (X r : MvPolynomial (Fin n) k) := by
    ext f j
    simp
  rw [AlgHom.map_orderedProdEval]
  have hy : (polynomialRepresentation P n F hF) ∘ y =
      (Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k)) ∘ X := funext h
  rw [hy]
  rw [← AlgHom.map_orderedProdEval, orderedProdEval_eq_aeval, aeval_X_left_apply,
    Algebra.lsmul_apply]

/-- An ambient polynomial family acts by pointwise multiplication. -/
@[simp]
theorem polynomialRepresentation_polynomialFamilyMap_apply
    (p f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (polynomialFamilyMap P n p) f = p * f := by
  funext i
  simp [polynomialFamilyMap_apply, map_sum, LinearMap.sum_apply, map_mul,
    mul_apply_eq_comp, polynomialRepresentation_orderedProdEval_y_apply,
    polynomialRepresentation_e_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]

/-- The polynomial ring on each source sequence embeds in the presented algebra. -/
theorem orderedProdEval_y_mul_e_injective (i : Fin n → I) :
    Function.Injective fun p : MvPolynomial (Fin n) k ↦
      orderedProdEval (y (P := P)) p * e i := by
  obtain ⟨F, hF⟩ := P.exists_mul_rename_swap_eq_Q
  intro p q h
  simpa using congrArg (fun a ↦ polynomialRepresentation P n F hF a (Pi.single i 1) i) h

/-- Over a nonzero coefficient ring, every sequence idempotent is nonzero. -/
theorem e_ne_zero [Nontrivial k] (i : Fin n → I) : e (P := P) i ≠ 0 := by
  intro h
  exact one_ne_zero (orderedProdEval_y_mul_e_injective P n i
    (by simp [h] : orderedProdEval y (1 : MvPolynomial (Fin n) k) * e i =
      orderedProdEval y (0 : MvPolynomial (Fin n) k) * e i))

/-- The presented algebra is nonzero over a nonzero ring whenever a sequence exists. -/
instance [Nontrivial k] [Nonempty (Fin n → I)] : Nontrivial (QuiverHeckeAlgebra P n) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n → I)›
  exact nontrivial_of_ne (e (P := P) i) 0 (e_ne_zero P n i)

section OrderedFactors

variable [LinearOrder I]

/-- The polynomial action with ordered crossing factors on finite-colour polynomial families. -/
instance instPolynomialModule :
    Module (QuiverHeckeAlgebra P n) ((Fin n → I) → MvPolynomial (Fin n) k) :=
  Module.compHom _ (polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)).toRingHom

/-- Scalar multiplication is the polynomial representation with ordered crossing factors. -/
@[simp]
theorem smul_eq_polynomialRepresentation (a : QuiverHeckeAlgebra P n)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    a • f = polynomialRepresentation P n P.crossingFactor
      (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j) a f := (rfl)

/-- The polynomial action agrees with multiplication by coefficient-ring scalars. -/
instance instPolynomialIsScalarTower :
    IsScalarTower k (QuiverHeckeAlgebra P n) ((Fin n → I) → MvPolynomial (Fin n) k) :=
  (polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)).isScalarTower_compHom

end OrderedFactors

end TauCeti.KLR.QuiverHeckeAlgebra
