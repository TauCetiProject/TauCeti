/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Perm
public import TauCeti.RepresentationTheory.Symmetric.Stable.CycleIndex
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# The permutation character on set partitions into blocks of equal size

Let `S_N = Equiv.Perm (Fin N)` act on the partitions of `Fin N` all of whose blocks have `m`
elements (`Finpartition.partCardSubMulAction`). This file computes the Frobenius characteristic of
the permutation character of this action, for `N = m * n`.

The action is transitive, so the characteristic is the cycle index `Z_G` of the stabilizer `G` of
one such partition `P`, an imprimitive wreath product of symmetric groups
(`TauCeti.stableFrobeniusCharacteristic_ofMulAction_eq_cycleIndex`). By Pólya's theorem `Z_G` is, in
`d` variables, the sum over the orbits of `G` on the colourings `Fin N → Fin d` of the monomial of
one colouring in each orbit. These orbits are the multisets of `#P.parts` multisets of `m` colours,
read off as the colour multisets of the blocks (`Finpartition.orbitRelQuotientEquivSym`), and the
monomial of a colouring is the product over the blocks of the monomials of their colours. Writing
the multisets of `m` colours as the monomials of degree `m`, the sum is therefore the complete
homogeneous symmetric polynomial `h_n` evaluated at all monomials of degree `m` in `d` variables:

`Z_G(x_0, …, x_(d-1)) = h_n((x^s)_s)`, where `s` runs over the multisets of `m` letters.

So the monomial coordinate of the characteristic at `m_γ`, for a partition `γ` of `m * n`, is the
number of multisets of `n` multisets of `m` letters in which each letter `i` occurs `γ_i` times in
total.

The plethysm `h_n[h_m]` takes the same value `h_n((x^s)_s)` in `d` variables, since the alphabet of
`h_m(x)` consists of the monomials of degree `m`, each once; this is how the characteristic is
identified with `h_n[h_m]`. Plethysm itself is not used in this file.

## Main results

* `TauCeti.coe_stableSymmetricProj_cycleIndex_stabilizer`: in `d` variables, the cycle index of the
  stabilizer of a partition into blocks of `m` elements is `h_k` evaluated at the monomials of
  degree `m`, for `k` the number of blocks.
* `TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristic_partCardSubMulAction`: in `d`
  variables, the characteristic of the permutation character on the partitions of `Fin (m * n)`
  into blocks of `m` elements is `h_n` evaluated at the monomials of degree `m`.
* `TauCeti.stableMsymmBasis_repr_stableFrobeniusCharacteristic_partCardSubMulAction`: its
  coordinate at `m_γ` is the number of multisets of `n` multisets of `m` letters with `γ_i`
  occurrences of each letter `i`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 7 and 8, for the permutation character on set partitions and `h_n[h_m]`.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.24, for the cycle index and Pólya's
  theorem.
-/

public section

namespace TauCeti

open Equiv Finset MulAction MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- **The cycle index of the stabilizer of a partition into blocks of `m` elements**: in `d`
variables it is the complete homogeneous symmetric polynomial `h_k`, for `k` the number of blocks,
evaluated at the monomials of degree `m`, indexed by the multisets of `m` letters. -/
theorem coe_stableSymmetricProj_cycleIndex_stabilizer {N m : ℕ}
    {P : Finpartition (univ : Finset (Fin N))} (hP : ∀ B ∈ P.parts, #B = m) (d : ℕ) :
    (stableSymmetricProj R N d (cycleIndex R (stabilizer (Perm (Fin N)) P)) :
        MvPolynomial (Fin d) R) =
      aeval (fun s : Sym (Fin d) m => ((s : Multiset (Fin d)).map X).prod)
        (hsymm (Sym (Fin d) m) R #P.parts) := by
  have := Fintype.ofFinite (orbitRel.Quotient (stabilizer (Perm (Fin N)) P)ᵈᵐᵃ (Fin N → Fin d))
  rw [coe_stableSymmetricProj_cycleIndex_eq_sum_orbits, hsymm, map_sum]
  refine Fintype.sum_equiv (Finpartition.orbitRelQuotientEquivSym hP) _ _ fun ω => ?_
  -- The monomial of a colouring is the product over the blocks of the monomials of their colours,
  -- and these are read off from the colour multisets of the blocks.
  have hω := Finpartition.map_coe_orbitRelQuotientEquivSym_mk hP ω.out
  rw [Quotient.out_eq'] at hω
  have hsplit : ((Finpartition.orbitRelQuotientEquivSym hP ω : Multiset (Sym (Fin d) m)).map
      fun s : Sym (Fin d) m => ((s : Multiset (Fin d)).map X).prod) =
      ((Finpartition.orbitRelQuotientEquivSym hP ω : Multiset (Sym (Fin d) m)).map
        fun s : Sym (Fin d) m => (s : Multiset (Fin d))).map
        fun t => (t.map (X : Fin d → MvPolynomial (Fin d) R)).prod := by
    rw [Multiset.map_map, Function.comp_def]
  rw [map_multiset_prod, Multiset.map_map, ← P.prod_prod_parts]
  simp only [Function.comp_def, aeval_X]
  -- The sum defining `hsymm` projects `Sym` to `Multiset` by `Sym.val`, the coercion in `hsplit`.
  refine Eq.trans ?_ (congrArg Multiset.prod hsplit).symm
  rw [hω, Multiset.map_map, prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun B _ => ?_)
  rw [Function.comp_apply, Multiset.map_map, prod_eq_multiset_prod, Function.comp_def]

variable {m n : ℕ}

/-- **The permutation character on set partitions into blocks of equal size**: in `d` variables,
the Frobenius characteristic of the permutation character of `S_(m n)` on the partitions of
`Fin (m * n)` into `n` blocks of `m` elements is the complete homogeneous symmetric polynomial `h_n`
evaluated at the monomials of degree `m`, indexed by the multisets of `m` letters. -/
theorem coe_stableSymmetricProj_stableFrobeniusCharacteristic_partCardSubMulAction
    (hm : m ≠ 0) (d : ℕ) :
    (stableSymmetricProj ℂ (m * n) d (stableFrobeniusCharacteristic (m * n)
        (ClassFunction.ofCharacter (Representation.ofMulAction ℂ (Perm (Fin (m * n)))
          (Finpartition.partCardSubMulAction (Fin (m * n)) m)))) : MvPolynomial (Fin d) ℂ) =
      aeval (fun s : Sym (Fin d) m => ((s : Multiset (Fin d)).map X).prod)
        (hsymm (Sym (Fin d) m) ℂ n) := by
  obtain ⟨P, hP⟩ := Finpartition.exists_forall_card_eq_of_dvd (α := Fin (m * n)) (m := m)
    (by rw [Fintype.card_fin]; exact Nat.dvd_mul_right m n)
  have hstab : stabilizer (Perm (Fin (m * n)))
      (⟨P, Finpartition.mem_partCardSubMulAction.2 hP⟩ : Finpartition.partCardSubMulAction _ m) =
      stabilizer (Perm (Fin (m * n))) P :=
    Subgroup.ext fun σ => by
      simp only [mem_stabilizer_iff, ← Subtype.val_inj, SubMulAction.val_smul]
  rw [stableFrobeniusCharacteristic_ofMulAction_eq_cycleIndex _
      ⟨P, Finpartition.mem_partCardSubMulAction.2 hP⟩, hstab,
    coe_stableSymmetricProj_cycleIndex_stabilizer hP, Finpartition.card_parts_eq_card_div hP,
    card_univ, Fintype.card_fin, Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]

/-- **The monomial coordinates of the permutation character on set partitions count multisets of
multisets**: for a partition `γ` of `m * n` and any `d` at least its number of parts, the
coordinate at `m_γ` of the Frobenius characteristic of the permutation character of `S_(m n)` on
the partitions of `Fin (m * n)` into blocks of `m` elements is the number of multisets of `n`
multisets of `m` letters from `Fin d` in which each letter `i` occurs `γ_i` times in total. -/
theorem stableMsymmBasis_repr_stableFrobeniusCharacteristic_partCardSubMulAction (hm : m ≠ 0)
    (γ : (m * n).Partition) {d : ℕ} (hd : γ.parts.card ≤ d) :
    (stableMsymmBasis ℂ (m * n)).repr (stableFrobeniusCharacteristic (m * n)
        (ClassFunction.ofCharacter (Representation.ofMulAction ℂ (Perm (Fin (m * n)))
          (Finpartition.partCardSubMulAction (Fin (m * n)) m)))) γ =
      Nat.card {t : Sym (Sym (Fin d) m) n //
        Multiset.toFinsupp ((t : Multiset (Sym (Fin d) m)).bind (↑)) =
          rowLenWeight d (YoungDiagram.ofPartition γ)} := by
  classical
  rw [stableMsymmBasis_repr_apply _ γ hd,
    coe_stableSymmetricProj_stableFrobeniusCharacteristic_partCardSubMulAction hm, hsymm, map_sum,
    coeff_sum]
  -- The term of `t` is the monomial of the letters of all the multisets in `t`.
  have hterm (t : Sym (Sym (Fin d) m) n) :
      aeval (fun s : Sym (Fin d) m =>
          ((s : Multiset (Fin d)).map (X : Fin d → MvPolynomial (Fin d) ℂ)).prod)
          (((t : Multiset (Sym (Fin d) m)).map X).prod : MvPolynomial (Sym (Fin d) m) ℂ) =
        monomial (Multiset.toFinsupp ((t : Multiset (Sym (Fin d) m)).bind (↑))) 1 := by
    rw [map_multiset_prod, Multiset.map_map, ← prod_map_X_eq_monomial, Multiset.map_bind,
      Multiset.prod_bind]
    simp
  refine (Finset.sum_congr rfl fun t _ =>
    congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff _) (hterm t)).trans ?_
  simp only [coeff_monomial, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end TauCeti
