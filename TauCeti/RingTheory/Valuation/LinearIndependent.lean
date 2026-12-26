/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Data.Int.LinearCongruence
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Linear independence from distinct valuations

Let `v` be a valuation on an algebra `B` over a commutative ring `A`, and let `f` be a family of
elements of `B`. Suppose that every nonzero scalar multiple `a • f i` has nonzero valuation, and
that multiples of two different members of the family never have the same valuation. Then `f` is
linearly independent over `A`: in a linear combination with a nonzero coefficient, the summand of
largest valuation is unique, so it dictates the valuation of the sum, which cannot vanish.

When `v` is trivial on `A`, the hypothesis only asks the members of the family to have pairwise
distinct nonzero valuations. When `v` is not trivial on `A`, it asks their valuations to lie in
different cosets of the image of `A`. This is how the value-group index of a valued field
extension, and with it the ramification index, is bounded by the degree of the extension.

Several valuations give a second criterion. If `v i` are valuations on an algebra over a field `K`,
all at most `1` on a valuation subring `O` of `K`, and `e i` is strictly the largest member of a
family `e` for `v i`, then `e` is linearly independent over `K`: in a relation, divide by a
coefficient dividing all the others in `O`, and the summand `e k` dominates for `v k`. This is how
the number of extensions of a valuation to a finite extension is bounded by the degree.

Residues give a third criterion. If `vL` extends `vK` and the residues of elements `y i` of the
valuation ring of `vL` are linearly independent over the residue field of `vK`, then the `y i`
behave like an orthonormal family: a combination `∑ cᵢ yᵢ` has the value of its largest
coefficient, so the `y i` are linearly independent. This is how the residue degree of an extension
is bounded by its degree.

If the orders of nonzero base scalars are multiples of `r`, an order shift coprime to
`r` separates the first `r` iterates of a vector of finite order modulo `r`.

## Main results

* `AddValuation.linearIndependent_iterate_of_coprime`: independence of the first `r`
  iterates from a coprime shift of additive valuation.

* `Valuation.linearIndependent_of_map_smul_ne`: a family whose nonzero scalar multiples have
  nonzero valuations, distinct for different members, is linearly independent.
* `Valuation.map_smul_ne_of_quotient_valueGroup`: nonzero scalar multiples of elements with
  valuations in distinct cosets of the base value group have distinct valuations.
* `Valuation.exists_map_eq_map_smul_of_quotient_valueGroup`: conversely, elements with
  valuations in the same coset of the base value group differ in valuation by a scalar.
* `Valuation.linearIndependent_of_quotient_valueGroup` and
  `Valuation.exists_linearIndependent_quotient_valueGroup`: elements with valuations in distinct
  cosets of the base value group are linearly independent, and on a division ring a family
  indexed by the value-group quotient exists.
* `Valuation.linearIndependent_of_map_lt`: a family in which each member strictly dominates the
  others for its own valuation, the valuations being bounded on a common valuation subring of the
  scalars, is linearly independent.
* `Valuation.HasExtension.map_sum_smul_eq_sup`: if the residues of the `y i ∈ L₀` with `i ∈ s`
  are linearly independent over the residue field of `K`, then `vL (∑ i ∈ s, c i • y i)` is the
  largest of the values `vL (c i)`.
* `Valuation.HasExtension.linearIndependent_of_linearIndependent_residue`: such `y i` are linearly
  independent over `K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II,
  Proposition 6.8, for the inequality `e f ≤ n` proved by this argument.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §3.2,
  for the bound on the number of extensions of a valuation by the degree.
-/

public section

namespace Valuation

open MonoidWithZeroHom

section MonoidWithZero

variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

/-- **Elements whose multiples have distinct valuations are linearly independent.** If every
nonzero scalar multiple `a • f i` has nonzero valuation, and `v (a • f i) ≠ v (b • f j)` for
`i ≠ j` and nonzero scalars `a` and `b`, then `f` is linearly independent over `A`. -/
theorem linearIndependent_of_map_smul_ne {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (v : Valuation B Γ₀) {ι : Type*} {f : ι → B} (hf : ∀ i (a : A), a ≠ 0 → v (a • f i) ≠ 0)
    (hne : ∀ i j, i ≠ j → ∀ a b : A, a ≠ 0 → b ≠ 0 → v (a • f i) ≠ v (b • f j)) :
    LinearIndependent A f := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  -- Restrict to the summands with nonzero coefficient; they have the same sum.
  set t := s.filter fun i ↦ g i ≠ 0 with ht
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hgi⟩
  have hsum' : ∑ i ∈ t, g i • f i = 0 := by
    rw [← hsum, ht]
    exact Finset.sum_filter_of_ne fun i _ h hg ↦ h (by rw [hg, zero_smul])
  -- The summand of largest valuation is unique, so it dictates the valuation of the sum.
  obtain ⟨j, hjt, hmax⟩ := t.exists_max_image (fun i ↦ v (g i • f i)) ⟨i, hit⟩
  have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjt).2
  have hlt : ∀ i ∈ t \ {j}, v (g i • f i) < v (g j • f j) := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact lt_of_le_of_ne (hmax i hi.1) (hne i j hi.2 _ _ (Finset.mem_filter.mp hi.1).2 hgj)
  have h := v.map_sum_eq_of_lt hjt hlt
  rw [hsum', v.map_zero] at h
  exact hf j (g j) hgj h.symm

/-- **Elements each dominating for its own valuation are linearly independent.** Let `v i` be
valuations on an algebra `C` over a field `K` with `v i ≤ 1` on a valuation subring `O` of `K`. If
`v i (e i) ≠ 0` and `v i (e j) < v i (e i)` for `j ≠ i`, then `e` is linearly independent over
`K`. -/
theorem linearIndependent_of_map_lt {K C : Type*} [Field K] [Ring C] [Algebra K C]
    {O : ValuationSubring K} {ι : Type*} {Γ : ι → Type*}
    [∀ i, LinearOrderedCommMonoidWithZero (Γ i)] (v : ∀ i, Valuation C (Γ i))
    (hO : ∀ i, ∀ a ∈ O, v i (algebraMap K C a) ≤ 1) {e : ι → C} (he : ∀ i, v i (e i) ≠ 0)
    (hlt : ∀ i j, j ≠ i → v i (e j) < v i (e i)) : LinearIndependent K e := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  by_contra hne
  -- a coefficient `g k` dividing all the others in `O`
  obtain ⟨k, hks, hgk, hO'⟩ := O.exists_ne_zero_and_div_mem ⟨i₀, hi₀, hne⟩
  -- after dividing by `g k`, the summand `e k` dominates for `v k`
  have hsum : e k + ∑ i ∈ s.erase k, (g i / g k) • e i = 0 := by
    have h := congrArg ((g k)⁻¹ • ·) hg
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h
    rw [← Finset.add_sum_erase _ _ hks, inv_mul_cancel₀ hgk, one_smul] at h
    simpa only [div_eq_inv_mul] using h
  have hlt' : v k (∑ i ∈ s.erase k, (g i / g k) • e i) < v k (e k) := by
    refine Valuation.map_sum_lt _ (he k) fun i hi ↦ ?_
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hO k _ (hO' i (Finset.mem_of_mem_erase hi))))
      (hlt k i (Finset.ne_of_mem_erase hi))
  have := (v k).map_add_eq_of_lt_left hlt'
  rw [hsum, map_zero] at this
  exact he k this.symm

end MonoidWithZero

section QuotientValueGroup

variable {K L Γ : Type*} [Field K] [Ring L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

/-- **Scalar multiples of elements with valuations in distinct cosets have distinct valuations.**
If `e i ∈ L` has nonzero valuation `g i` and the classes of `g i` modulo
`(w.comap (algebraMap K L)).valueGroup` are pairwise distinct, then `w (a • e i) ≠ w (b • e j)`
for `i ≠ j` and nonzero `a b : K`. -/
theorem map_smul_ne_of_quotient_valueGroup {ι : Type*} {e : ι → L} {g : ι → w.valueGroup}
    (hg : ∀ i, w (e i) = ((g i : Γˣ) : Γ))
    (hinj : Function.Injective fun i ↦
      QuotientGroup.mk
        (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) (g i))
    {i j : ι} (hij : i ≠ j) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : w (a • e i) ≠ w (b • e j) := by
  intro heq
  have hne (c : K) (hc : c ≠ 0) : w (algebraMap K L c) ≠ 0 :=
    ((hc.isUnit.map (algebraMap K L)).map w).ne_zero
  have hmem (c : K) (hc : c ≠ 0) :
      Units.mk0 (w (algebraMap K L c)) (hne c hc) ∈ (w.comap (algebraMap K L)).valueGroup :=
    mem_valueGroup _ ⟨c, by rw [coe_toMonoidWithZeroHom, comap_apply, Units.val_mk0]⟩
  set ua := Units.mk0 (w (algebraMap K L a)) (hne a ha)
  set ub := Units.mk0 (w (algebraMap K L b)) (hne b hb)
  have hu : ua * (g i : Γˣ) = ub * (g j : Γˣ) :=
    Units.ext <| by simpa [ua, ub, Algebra.smul_def, map_mul, hg] using heq
  have hrel : ((g i : Γˣ))⁻¹ * (g j : Γˣ) = ua * ub⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, mul_comm (g i : Γˣ) ua, hu, mul_right_comm,
      mul_inv_cancel, one_mul]
  exact hij (hinj (QuotientGroup.eq.mpr
    (by simpa [Subgroup.mem_subgroupOf, hrel] using mul_mem (hmem a ha) (inv_mem (hmem b hb)))))

/-- **Elements with valuations in the same coset differ by the valuation of a scalar.** If
`x y ∈ L` have nonzero valuations `g` and `h` with the same class modulo
`(w.comap (algebraMap K L)).valueGroup`, then `w x = w (a • y)` for some `a : K`. This is the
converse of `Valuation.map_smul_ne_of_quotient_valueGroup`. -/
theorem exists_map_eq_map_smul_of_quotient_valueGroup {x y : L} {g h : w.valueGroup}
    (hx : w x = ((g : Γˣ) : Γ)) (hy : w y = ((h : Γˣ) : Γ))
    (hgh : QuotientGroup.mk
        (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g =
      QuotientGroup.mk h) :
    ∃ a : K, w x = w (a • y) := by
  obtain ⟨a, ha⟩ :=
    mem_valueGroup_iff.1 (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hgh.symm))
  refine ⟨a, ?_⟩
  rw [coe_toMonoidWithZeroHom, comap_apply] at ha
  rw [Algebra.smul_def, map_mul, ha, hx, hy, ← Units.val_mul]
  simp

/-- **Elements with valuations in distinct cosets of the base value group are linearly
independent.** If `e i ∈ L` has nonzero valuation `g i` and the classes of `g i` modulo
`(w.comap (algebraMap K L)).valueGroup` are pairwise distinct, then `e` is `K`-linearly
independent. -/
theorem linearIndependent_of_quotient_valueGroup {ι : Type*} {e : ι → L} {g : ι → w.valueGroup}
    (hg : ∀ i, w (e i) = ((g i : Γˣ) : Γ))
    (hinj : Function.Injective fun i ↦
      QuotientGroup.mk
        (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) (g i)) :
    LinearIndependent K e := by
  refine w.linearIndependent_of_map_smul_ne (fun i a ha ↦ ?_) fun i j hij a b ha hb ↦
    w.map_smul_ne_of_quotient_valueGroup hg hinj hij ha hb
  rw [Algebra.smul_def, map_mul, hg]
  exact mul_ne_zero (((ha.isUnit.map (algebraMap K L)).map w).ne_zero) (Units.ne_zero _)

end QuotientValueGroup

section DivisionRing

variable {K L Γ : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

/-- Choosing one element of `L` in each coset of the base value group produces a `K`-linearly
independent family indexed by the value-group quotient, with the valuation of each chosen element
lying in its indexing coset. -/
theorem exists_linearIndependent_quotient_valueGroup :
    ∃ e : (w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) → L,
      LinearIndependent K e ∧
        ∀ q, ∃ g : w.valueGroup, w (e q) = ((g : Γˣ) : Γ) ∧
          QuotientGroup.mk
            (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g = q := by
  classical
  set H := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup
  have hex (q : w.valueGroup ⧸ H) : ∃ y : L, w y = ((q.out : Γˣ) : Γ) := by
    simpa only [coe_toMonoidWithZeroHom] using mem_valueGroup_iff.mp q.out.property
  refine ⟨fun q ↦ (hex q).choose, w.linearIndependent_of_quotient_valueGroup
    (fun q ↦ (hex q).choose_spec) fun q₁ q₂ hq ↦ by simpa using hq,
    fun q ↦ ⟨q.out, (hex q).choose_spec, QuotientGroup.out_eq' q⟩⟩

end DivisionRing

end Valuation

namespace AddValuation

variable {K L V : Type*} [CommRing K] [Ring L] [Algebra K L] [AddCommGroup V] [Module K V]
  (v : AddValuation L (WithTop ℤ)) (e : V →ₗ[K] L) (D : V → V)

/-- If the order on nonzero base scalars takes values in multiples of `r` and a
function increases the order by `a` coprime to `r`, the first `r` iterates of any vector
whose image has finite order are linearly independent. -/
theorem linearIndependent_iterate_of_coprime (r : ℕ) (a : ℤ) (hcop : Nat.Coprime a.natAbs r)
    (hv : ∀ t : K, t ≠ 0 → ∃ s : ℤ, v (algebraMap K L t) = ↑((r : ℤ) * s))
    (hD : ∀ x, v (e (D x)) = a + v (e x)) (x : V) (hx : v (e x) ≠ ⊤) :
    LinearIndependent K (fun i : Fin r => D^[i.val] x) := by
  apply LinearIndependent.of_comp e
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hx
  have ho (i : ℕ) : v (e (D^[i] x)) = ↑((i : ℤ) * a + b) := by
    have hs : Function.Semiconj (fun y => v (e y)) D ((↑a : WithTop ℤ) + ·) := hD
    simpa [add_left_iterate, ← hb, ← WithTop.coe_nsmul, nsmul_eq_mul] using
      hs.iterate_right i x
  have scalar (i : Fin r) (t : K) (ht : t ≠ 0) :
      ∃ s : ℤ, v (t • e (D^[i.val] x)) = ↑((r : ℤ) * s + i.val * a + b) := by
    obtain ⟨s, hs⟩ := hv _ ht
    refine ⟨s, ?_⟩
    rw [Algebra.smul_def, v.map_mul, hs, ho, ← WithTop.coe_add, add_assoc]
  apply Valuation.linearIndependent_of_map_smul_ne (AddValuation.toValuation v)
  · intro i t ht
    obtain ⟨_, hs⟩ := scalar i t ht
    rw [AddValuation.toValuation_apply, Function.comp_apply, hs]
    exact WithTop.coe_ne_top
  · intro i j hij t u ht hu he
    obtain ⟨s, hs⟩ := scalar i t ht
    obtain ⟨l, hl⟩ := scalar j u hu
    simp only [AddValuation.toValuation_apply, Multiplicative.ofAdd.injective.eq_iff,
      OrderDual.toDual.injective.eq_iff, Function.comp_apply, hs, hl, WithTop.coe_eq_coe,
      add_left_inj] at he
    have hg : Int.gcd a r = 1 := by simpa [Int.gcd] using hcop
    apply hij
    apply Fin.ext
    apply Int.eq_of_add_mul_modEq a hg (c := 0) i.isLt j.isLt
    exact Int.modEq_iff_dvd.mpr ⟨s - l, by linear_combination -he⟩

end AddValuation

namespace Valuation.HasExtension

section Residue

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

open IsLocalRing

/-- **Residually independent elements are orthonormal.** If the residues of the `y i ∈ L₀` with
`i ∈ s` are linearly independent over the residue field of `K`, then a combination
`∑ i ∈ s, c i • y i` with coefficients in `K` has the largest of the values `vL (c i)`. -/
theorem map_sum_smul_eq_sup {ι : Type*} {y : ι → L₀} {s : Finset ι}
    (hy : LinearIndepOn (ResidueField K₀) (fun i ↦ residue L₀ (y i)) (s : Set ι)) (c : ι → K) :
    vL (∑ i ∈ s, c i • (y i : L)) = s.sup fun i ↦ vL (algebraMap K L (c i)) := by
  classical
  refine le_antisymm (vL.map_sum_le fun i hi ↦ ?_) ?_
  · rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_right' ((vL.mem_valuationSubring_iff _).1 (y i).property)).trans
      (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [bot_eq_zero]
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup s hs fun i ↦ vL (algebraMap K L (c i))
  rw [hsup]
  rcases eq_or_ne (c j) 0 with hcj | hcj
  · simp [hcj]
  -- Divided by `c j`, the coefficients lie in `K₀` and the one at `j` is `1`.
  have hle (i) (hi : i ∈ s) : vK (c i / c j) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((vK.pos_iff).2 hcj), ← val_map_le_iff vK vL, ← hsup]
    exact Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi
  let a : ι → K₀ := fun i ↦
    if h : vK (c i / c j) ≤ 1 then ⟨c i / c j, (vK.mem_valuationSubring_iff _).2 h⟩ else 0
  have ha (i) (hi : i ∈ s) : (a i : K) = c i / c j := by simp only [a, hle i hi, ↓reduceDIte]
  let r : L₀ := ∑ i ∈ s, algebraMap K₀ L₀ (a i) * y i
  have hr : ∑ i ∈ s, c i • (y i : L) = algebraMap K L (c j) * r := by
    push_cast [r, coe_algebraMap_valuationSubring_eq, Finset.mul_sum, Algebra.smul_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ha i hi, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcj]
  -- The residue of `r` is a combination of the residues of the `y i` with coefficient `1` at `j`.
  have hres : residue L₀ r = ∑ i ∈ s, residue K₀ (a i) • residue L₀ (y i) := by
    simp only [r, map_sum, map_mul, Algebra.smul_def, ResidueField.algebraMap_residue]
  have hr1 : vL (r : L) = 1 := by
    refine le_antisymm ((vL.mem_valuationSubring_iff _).1 r.property) (not_lt.1 fun hlt ↦ ?_)
    have h0 : residue L₀ r = 0 := (residue_eq_zero_iff r).2 (vL.mem_maximalIdeal_iff.2 hlt)
    have haj : residue K₀ (a j) = 0 := linearIndepOn_finset_iff.1 hy _ (hres ▸ h0) j hj
    rw [show a j = 1 from Subtype.ext ((ha j hj).trans (div_self hcj)), map_one] at haj
    exact one_ne_zero haj
  rw [hr, map_mul, hr1, mul_one]

/-- **Residually independent elements are linearly independent.** If the residues of `y i ∈ L₀`
are linearly independent over the residue field of `K`, then the `y i` are linearly independent
over `K`. -/
theorem linearIndependent_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    LinearIndependent K fun i ↦ (y i : L) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := map_sum_smul_eq_sup vK vL (hy.linearIndepOn s) c
  rw [hc, map_zero] at h
  have hci := (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi).trans h.ge
  simpa using hci

end Residue

end Valuation.HasExtension

end
