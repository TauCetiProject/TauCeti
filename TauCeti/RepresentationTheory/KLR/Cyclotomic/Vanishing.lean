/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content
public import TauCeti.Algebra.NilHecke.Vanishing
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
import TauCeti.RepresentationTheory.KLR.BraidPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Vanishing of cyclotomic quiver Hecke algebras along a colour

Let `R^Λₙ` be the cyclotomic quotient of the quiver Hecke algebra on `n` strands. For every
content `β` and every colour `c`, the fixed-content quotient `R^Λ(β + mα_c)` is zero once `m` is
large enough (`CyclotomicQuiverHeckeAlgebra.exists_forall_subsingleton_corner`). This is the
statement that the functors adding a strand of colour `c` act locally nilpotently on the
cyclotomic quotients. It holds over every commutative ring and for all parameters.

The argument has two inputs.

* *Blocks of equal colours.* If the sequence `i` has colour `c` on `m` consecutive strands, the
  dots and crossings of that block, compressed to the corner of `e(i)`, satisfy the nilHecke
  relations on `m` strands (crossings go to negative divided differences). If the first dot of
  the block satisfies a monic polynomial of degree less than `m` on `e(i)`, the nilHecke algebra
  on `m` strands collapses (`TauCeti.NilHeckeAlgebra.subsingleton_of_aeval_x_eq_zero`), so
  `e(i)` is zero (`QuiverHeckeAlgebra.map_e_eq_zero_of_aeval_map_y_mul_map_e_eq_zero`).
* *Uniform dot relations.* The dot on strand `r` satisfies a monic polynomial which depends only
  on `r`, not on the number of strands
  (`CyclotomicQuiverHeckeAlgebra.exists_monic_forall_aeval_mkAlgHom_y_eq_zero`).

An induction on the number of letters different from `c` then shows: given `K`, there is `N`
such that `e(i)` vanishes whenever some initial segment of `i` has at most `K` letters different
from `c` and at least `N` letters equal to `c`. Split that segment at its last letter different
from `c`. Either many letters `c` precede it, and the induction hypothesis applies, or the
segment ends in a long block of `c`, starting at a bounded position, and the block argument
applies. With no letters different from `c`, the first input gives the sharp bound
`e(i) = 0` when `i` begins with more than `Λ(c)` letters `c`
(`CyclotomicQuiverHeckeAlgebra.mkAlgHom_e_eq_zero_of_lt`).

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.map_e_eq_zero_of_aeval_map_y_mul_map_e_eq_zero`: a short monic
  relation of the first dot of a block of equal colours kills the sequence idempotent.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.mkAlgHom_e_eq_zero_of_lt`: `e(i) = 0` in `R^Λₙ` when
  `i` begins with more than `Λ(c)` strands of colour `c`.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_forall_mkAlgHom_e_eq_zero`: for each content
  `β` and colour `c`, `e(i) = 0` in `R^Λₙ` for every sequence `i` of content `β + mα_c` with
  `m ≫ 0`.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_forall_subsingleton_corner`: the
  fixed-content cyclotomic quotient `R^Λ(β + mα_c)` is zero for `m ≫ 0`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. 190 (2012), §4, Lemma 4.3, for the vanishing
  of cyclotomic quotients along a colour.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke algebra acting on a block of strands of one colour.
-/

public section

noncomputable section

namespace TauCeti.KLR

open Polynomial

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The nilHecke relations on a block of equal colours. Let `i` have equal colours at the strands
`p + r` and `p + r + 1` for every `r < m - 1`. An algebra map `Θ` on a subalgebra containing the
dots and the crossings of the block, which only depends on its arguments times `e(i)` on the
right, sends the dots of the block and the negated crossings to elements satisfying the nilHecke
relations on `m` strands. -/
private theorem relations_block {C : Type*} [Ring C] [Algebra k C] {i : Fin n → I} {p : Fin n}
    {m : ℕ} (hpm : (p : ℕ) + m ≤ n) (hcr : ∀ r : Fin (m - 1), (p : ℕ) + r < n - 1)
    (hcol : ∀ r : Fin (m - 1), i ⟨p + r, by have := hcr r; omega⟩ =
      i ⟨p + r + 1, by have := hcr r; omega⟩)
    {S : Subalgebra k (QuiverHeckeAlgebra P n)} (hyS : ∀ t, y t ∈ S)
    (hψS : ∀ r : Fin (m - 1), psi ⟨p + r, hcr r⟩ ∈ S) (Θ : S →ₐ[k] C)
    (hΘ : ∀ {a b : S}, a.val * e i = b.val * e i → Θ a = Θ b) :
    NilHeckeAlgebra.Relations (fun t : Fin m => Θ ⟨y ⟨p + t, by omega⟩, hyS _⟩)
      (fun r => Θ (-⟨psi ⟨p + r, hcr r⟩, hψS r⟩)) := by
  have hcomm {a b : S} (h : Commute a.val b.val) : Commute (Θ a) (Θ b) :=
    (show Commute a b from Subtype.ext h.eq).map Θ
  refine
    { dots := fun a b => hcomm (commute_y _ _)
      square := fun r => ?_
      distant := fun {r s} h =>
        hcomm (by simpa using (commute_psi (.inl (by simp; omega))).neg_left.neg_right)
      braid := fun {r s} h => ?_
      commute_d_x := fun r t h₀ h₁ =>
        hcomm (by simpa using (commute_psi_y _ _ (by simp; omega) (by simp; omega)).neg_left)
      x_mul_d := fun r => ?_
      d_mul_x := fun r => ?_ }
  · rw [← map_mul, ← map_zero Θ]
    refine hΘ ?_
    simp only [neg_mul_neg, Subalgebra.coe_mul, ZeroMemClass.coe_zero, zero_mul]
    exact psi_mul_self_mul_e_of_eq _ (hcol r)
  · -- The braid defect vanishes on equal colours.
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine hΘ ?_
    simp only [Subalgebra.coe_mul, NegMemClass.coe_neg, neg_mul, mul_neg, neg_neg, neg_inj]
    have hb := psi_braid (P := P) (r := ⟨p + r, hcr r⟩) (s := ⟨p + s, hcr s⟩)
      (by dsimp only; omega) i
    have hrs : i ⟨p + r, by have := hcr r; omega⟩ = i ⟨p + s, by have := hcr s; omega⟩ :=
      (hcol r).trans (congrArg i (Fin.ext (by dsimp only; omega)))
    simp only [hrs, P.braidPolynomial_self, map_zero, zero_mul, ite_self, sub_mul,
      sub_eq_zero] at hb
    exact hb.symm
  · rw [← map_mul, ← map_mul, ← map_one Θ, ← map_add]
    refine hΘ ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one, NegMemClass.coe_neg]
    have hq := psi_mul_y (P := P) ⟨p + r, hcr r⟩ i
    simp only [hcol r, ↓reduceIte] at hq
    linear_combination (norm := noncomm_ring) hq
  · rw [← map_mul, ← map_mul, ← map_one Θ, ← map_add]
    refine hΘ ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one, NegMemClass.coe_neg]
    have hq := y_mul_psi (P := P) ⟨p + r, hcr r⟩ i
    simp only [hcol r, ↓reduceIte] at hq
    linear_combination (norm := noncomm_ring) hq

/-- **A block of equal colours collapses under a short monic dot relation.** Let `i` have colour
`c` on the `m` strands `p, …, p + m - 1`, and suppose that in a representation `f` the first dot
of that block satisfies `g(y_p) e(i) = 0` for a monic `g` of degree less than `m`. Then
`f(e(i)) = 0`. The block's dots and negated crossings, compressed to the corner of `f(e(i))`,
give a representation of the nilHecke algebra on `m` strands, which must be zero. -/
theorem map_e_eq_zero_of_aeval_map_y_mul_map_e_eq_zero (f : QuiverHeckeAlgebra P n →ₐ[k] B)
    {i : Fin n → I} {c : I} {p : Fin n} {m : ℕ} (hpm : (p : ℕ) + m ≤ n)
    (hi : ∀ t : Fin n, p ≤ t → (t : ℕ) < p + m → i t = c) {g : k[X]} (hg : g.Monic)
    (hdeg : g.natDegree < m) (h : aeval (f (y p)) g * f (e i) = 0) : f (e i) = 0 := by
  set E := f (e i)
  -- Work with the elements whose image commutes with `E`; there `E` is a central idempotent.
  set C := Subalgebra.centralizer k ({E} : Set B)
  set S := C.comap f
  have hS {a : QuiverHeckeAlgebra P n} (ha : Commute a (e i)) : a ∈ S :=
    (Subalgebra.mem_comap _ _ _).mpr <| Subalgebra.mem_centralizer_iff k |>.mpr fun _ hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact (ha.map f).eq.symm
  have hEC : E ∈ C := Subalgebra.mem_centralizer_iff k |>.mpr fun _ h => by rw [h]
  have hidem : IsIdempotentElem (⟨E, hEC⟩ : C) :=
    Subtype.ext ((isIdempotentElem_e P n i).map f).eq
  have hcen : IsMulCentral (⟨E, hEC⟩ : C) := Set.mem_center_iff.mp <|
    Semigroup.mem_center_iff.mpr fun z =>
      Subtype.ext (Subalgebra.mem_centralizer_iff k |>.mp z.property E rfl).symm
  -- `Θ z` is the compression `E f(z)` of `f(z)` to the corner of `E`.
  let Θ : S →ₐ[k] hidem.Corner :=
    (hidem.compressAlgHom k hcen).comp ((f.comp S.val).codRestrict C fun z => z.property)
  have hΘ {a b : S} (hab : f a.val * E = f b.val * E) : Θ a = Θ b := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [Θ, AlgHom.comp_apply, IsIdempotentElem.val_compressAlgHom]
    -- The value of the codomain restriction is `f a` (`AlgHom.coe_codRestrict` holds by `rfl`),
    -- but `rw` does not see it through the subalgebra coercions.
    change E * f a.val = E * f b.val
    rw [Subalgebra.mem_centralizer_iff k |>.mp ((Subalgebra.mem_comap _ _ _).mp a.property) E rfl,
      Subalgebra.mem_centralizer_iff k |>.mp ((Subalgebra.mem_comap _ _ _).mp b.property) E rfl,
      hab]
  -- The crossings of the block fix `i`, so they commute with `e(i)`.
  have hcr (r : Fin (m - 1)) : (p : ℕ) + r < n - 1 :=
    (Nat.add_lt_add_left r.isLt p).trans_le <| by
      rw [← Nat.add_sub_assoc (Nat.zero_lt_of_lt hdeg)]
      exact Nat.sub_le_sub_right hpm 1
  have hcol (r : Fin (m - 1)) : i ⟨p + r, by have := hcr r; omega⟩ =
      i ⟨p + r + 1, by have := hcr r; omega⟩ := by
    have hr := r.isLt
    rw [hi _ (Fin.le_def.mpr (by dsimp only; omega)) (by dsimp only; omega),
      hi _ (Fin.le_def.mpr (by dsimp only; omega)) (by dsimp only; omega)]
  have hrel := relations_block hpm hcr hcol (fun t => hS (commute_y_e t i))
    (fun r => hS (commute_psi_e_of_eq _ (hcol r))) Θ
    fun hab => hΘ (by rw [← map_mul, ← map_mul, hab])
  -- The nilHecke algebra on `m` strands maps to the corner, so the corner is zero.
  have : Subsingleton hidem.Corner := by
    refine NilHeckeAlgebra.subsingleton_of_aeval_x_eq_zero (NilHeckeAlgebra.lift _ _ hrel) hg
      hdeg (i := ⟨0, by omega⟩) ?_
    rw [NilHeckeAlgebra.lift_x, aeval_algHom_apply, ← map_zero Θ]
    refine hΘ ?_
    rw [ZeroMemClass.coe_zero, map_zero, zero_mul, aeval_subalgebra_coe, ← aeval_algHom_apply]
    exact h
  simpa using congrArg (fun z : hidem.Corner => z.val.val) (Subsingleton.elim 1 0)

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- **The highest weight is killed by a long initial block.** In the cyclotomic quotient `R^Λₙ`,
`e(i) = 0` when the first `m` strands of `i` have colour `c` and `Λ(c) < m`. -/
theorem mkAlgHom_e_eq_zero_of_lt {i : Fin n → I} {c : I} {m : ℕ} (hmn : m ≤ n)
    (hi : ∀ t : Fin n, (t : ℕ) < m → i t = c) (hm : Λ c < m) :
    mkAlgHom (Λ := Λ) (e (P := P) i) = 0 := by
  have h0 : 0 < n := (Nat.zero_lt_of_lt hm).trans_le hmn
  refine map_e_eq_zero_of_aeval_map_y_mul_map_e_eq_zero mkAlgHom (p := ⟨0, h0⟩) (c := c)
    (by simpa using hmn) (fun t _ ht => hi t (by simpa using ht)) (monic_X_pow (Λ c))
    ((natDegree_X_pow_le _).trans_lt hm) ?_
  rw [aeval_X_pow, ← hi ⟨0, h0⟩ (Nat.zero_lt_of_lt hm)]
  exact mkAlgHom_y_pow_mul_mkAlgHom_e _ rfl i

/-- A sequence whose strands from position `l₁.length` on begin with `m` strands of colour `c`
vanishes in `R^Λₙ` when the dot at position `l₁.length` satisfies a monic polynomial of degree
less than `m`. -/
private theorem mkAlgHom_e_eq_zero_of_ofFn_eq {i : Fin n → I} {c : I} {g : k[X]}
    {l₁ l₂ : List I} {m : ℕ} (hi : List.ofFn i = l₁ ++ List.replicate m c ++ l₂)
    (hg : g.Monic) (hdeg : g.natDegree < m)
    (hgy : ∀ h : l₁.length < n, aeval (mkAlgHom (Λ := Λ) (y (P := P) ⟨l₁.length, h⟩)) g = 0) :
    mkAlgHom (Λ := Λ) (e (P := P) i) = 0 := by
  have hlen : n = l₁.length + m + l₂.length := by
    simpa [Nat.add_assoc] using congrArg List.length hi
  have hp : l₁.length < n := by omega
  refine map_e_eq_zero_of_aeval_map_y_mul_map_e_eq_zero mkAlgHom (p := ⟨l₁.length, hp⟩)
    (c := c) (by dsimp only; omega) (fun t ht₁ ht₂ => ?_) hg hdeg (by rw [hgy hp, zero_mul])
  rw [Fin.le_def] at ht₁
  dsimp only at ht₁ ht₂
  have h := List.getElem_of_eq hi (show (t : ℕ) < (List.ofFn i).length by simp)
  rwa [List.getElem_ofFn, List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega), List.getElem_replicate] at h

variable (P Λ) in
/-- **Vanishing along a colour, for initial segments.** For every `K` there is `N` such that
`e(i) = 0` in `R^Λₙ`, for every `n`, as soon as an initial segment of `i` has fewer than `K`
strands of colour different from `c` and at least `N` strands of colour `c`. The segment is
written `l ++ cʳ`. -/
private theorem exists_forall_mkAlgHom_e_eq_zero_of_ofFn_eq (c : I) (K : ℕ) :
    ∃ N, ∀ (n : ℕ) (i : Fin n → I) (l l₂ : List I) (r : ℕ),
      List.ofFn i = l ++ List.replicate r c ++ l₂ → l.countP (· ≠ c) < K →
        N ≤ l.count c + r → mkAlgHom (Λ := Λ) (e (P := P) i) = 0 := by
  -- One monic polynomial for the dot at each position, whatever the number of strands.
  choose g hg hgy using exists_monic_forall_aeval_mkAlgHom_y_eq_zero P Λ
  induction K with
  | zero => exact ⟨0, fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨N', hN'⟩ := ih
    set D := (Finset.range (K + N' + 1)).sup fun r => (g r).natDegree
    have hD {r : ℕ} (hr : r ≤ K + N') : (g r).natDegree ≤ D :=
      Finset.le_sup (f := fun r => (g r).natDegree) (Finset.mem_range.mpr (by omega))
    refine ⟨N' + D + 1, fun n i l => ?_⟩
    induction l using List.reverseRecOn with
    | nil =>
      -- The segment is a block of colour `c` at the start.
      intro l₂ r hi _ hr
      exact mkAlgHom_e_eq_zero_of_ofFn_eq hi (hg 0)
        ((hD (Nat.zero_le _)).trans_lt (by simp at hr; omega)) (hgy 0 n)
    | append_singleton l a ihl =>
      intro l₂ r hi hK hr
      by_cases ha : a = c
      · -- A last strand of colour `c` joins the final block.
        subst ha
        refine ihl l₂ (r + 1) (by simpa [List.replicate_succ] using hi) (by simpa using hK)
          (by rw [List.count_append, List.count_singleton_self] at hr; omega)
      · have hK' : l.countP (· ≠ c) < K := by
          have h1 : ([a] : List I).countP (· ≠ c) = 1 := by simp [ha]
          rw [List.countP_append, h1] at hK
          omega
        by_cases hl : N' ≤ l.count c
        · -- Many strands of colour `c` precede the last other colour.
          exact hN' n i l (a :: List.replicate r c ++ l₂) 0 (by simp [hi]) hK' (by simpa using hl)
        · -- The segment ends in a long block of colour `c` starting at a bounded position.
          have hcount : (l ++ [a]).count c = l.count c := by simp [List.count_append, ha]
          have hlen : l.length = l.countP (· ≠ c) + l.count c := by
            rw [List.count_eq_countP, List.length_eq_countP_add_countP (· ≠ c)]
            simp [beq_eq_decide]
          refine mkAlgHom_e_eq_zero_of_ofFn_eq hi (hg _) ((hD ?_).trans_lt ?_) (hgy _ n)
          · simp only [List.length_append, List.length_singleton]
            omega
          · rw [hcount] at hr
            omega

variable (P Λ) in
/-- **Vanishing of cyclotomic quiver Hecke algebras along a colour.** For every content `β` and
colour `c` there is `N` such that for `m ≥ N`, on any number of strands, the idempotent `e(i)` of
every sequence `i` of content `β + mα_c` vanishes in `R^Λₙ`. This holds for all parameters, over
every commutative ring. -/
theorem exists_forall_mkAlgHom_e_eq_zero (β : I →₀ ℕ) (c : I) :
    ∃ N, ∀ m, N ≤ m → ∀ (n : ℕ) (i : Fin n → I), content i = β + Finsupp.single c m →
      mkAlgHom (Λ := Λ) (e (P := P) i) = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_mkAlgHom_e_eq_zero_of_ofFn_eq P Λ c (β.degree + 1)
  refine ⟨N, fun m hm n i hi => hN n i (List.ofFn i) [] 0 (by simp) ?_ ?_⟩ <;>
  have hc : (List.ofFn i).count c = β c + m := by
    rw [List.count_ofFn, ← content_apply, hi]
    simp
  · have hlen : (List.ofFn i).length = (List.ofFn i).countP (· ≠ c) + (List.ofFn i).count c := by
      rw [List.count_eq_countP, List.length_eq_countP_add_countP (· ≠ c)]
      simp [beq_eq_decide]
    have hn : n = β.degree + m := by
      rw [← degree_content i, hi, map_add, Finsupp.degree_single]
    simp only [List.length_ofFn] at hlen
    omega
  · omega

variable (P Λ) in
/-- **The fixed-content cyclotomic quotient `R^Λ(β + mα_c)` is zero for `m ≫ 0`.** For every
content `β` and colour `c` there is `N` such that for `m ≥ N` the corner of `R^Λₙ` at the
content idempotent `e(β + mα_c)` is zero, on any number of strands. Equivalently, adding strands
of one colour acts locally nilpotently on the cyclotomic quotients. -/
theorem exists_forall_subsingleton_corner (β : I →₀ ℕ) (c : I) :
    ∃ N, ∀ m, N ≤ m → ∀ n : ℕ, Subsingleton
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (β + Finsupp.single c m)).Corner := by
  obtain ⟨N, hN⟩ := exists_forall_mkAlgHom_e_eq_zero P Λ β c
  refine ⟨N, fun m hm n => subsingleton_of_zero_eq_one (Subtype.ext ?_)⟩
  rw [IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_one, contentIdempotent_def,
    map_sum]
  exact (Finset.sum_eq_zero fun i hi => hN m hm n i (Finset.mem_filter.mp hi).2).symm

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
