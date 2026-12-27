/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.Basic
public import TauCeti.RingTheory.WittVector.Big.Divisors

/-!
# Truncated big Witt vectors of a `Λ`-ring

Let `A` be a commutative ring with an arithmetic `Λ`-structure, and let `S` be a truncation set.
Composing the coaction `A → W(A)` with restriction gives a ring homomorphism `s_S : A → W_S(A)`, a
section of the first coordinate, whose ghost components are the Adams operations. For the set of
divisors of a positive integer `m` it is written `s_m : A → W_m(A)`, and
`F_{m/d} ∘ s_m = s_d ∘ ψ_{m/d}`.

These sections describe the additive group of `W_m(A)`: every `x ∈ W_m(A)` has a unique expansion

`x = ∑_{d ∣ m} V_{m/d}(s_d(a_d))` with `a_d ∈ A`.

Both the Verschiebung and the sections are additive, so the coefficients `a_d` are additive in `x`,
in contrast to the Witt coordinates of `x`.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.truncatedCoaction Λ S`: the section `s_S : A →+* W_S(A)`.
* `TauCeti.ArithmeticLambdaStructure.expansionEquiv Λ m`: the additive isomorphism from families
  `(a_d)_{d ∣ m}` to `W_m(A)`, `(a_d) ↦ ∑_{d ∣ m} V_{m/d}(s_d(a_d))`.

## Main results

* `TauCeti.ArithmeticLambdaStructure.divisorsFrobenius_truncatedCoaction`:
  `F_{m/d} ∘ s_m = s_d ∘ ψ_{m/d}`.
* `TauCeti.ArithmeticLambdaStructure.divisors_induction_on`: an additive property of the elements of
  `W_m(A)` can be checked on the elements `V_{m/d}(s_d(a))`.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.4, Lemma 2.33.
-/

public section

noncomputable section

namespace TauCeti.ArithmeticLambdaStructure

open BigWitt TruncationSet BigWittVector

variable {A B : Type*} [CommRing A] [CommRing B] (Λ : ArithmeticLambdaStructure A)
  {S T : TruncationSet} {d m : ℕ}

variable (S) in
/-- The section `s_S : A → W_S(A)` given by a `Λ`-structure on `A`: the coaction `A → W(A)` followed
by restriction to the truncation set `S`. -/
def truncatedCoaction : A →+* BigWittVector S A :=
  (restrict le_top).comp Λ.coaction

theorem truncatedCoaction_apply (a : A) :
    Λ.truncatedCoaction S a = restrict le_top (Λ.coaction a) :=
  (rfl)

@[simp]
theorem truncatedCoaction_top : Λ.truncatedCoaction ⊤ = Λ.coaction := by
  ext a : 1
  rw [truncatedCoaction_apply, restrict_self, RingHom.id_apply]

@[simp]
theorem restrict_truncatedCoaction (h : T ≤ S) (a : A) :
    restrict h (Λ.truncatedCoaction S a) = Λ.truncatedCoaction T a := by
  rw [truncatedCoaction_apply, restrict_restrict, truncatedCoaction_apply]

/-- The ghost components of `s_S(a)` are the elements `ψ_n(a)`. -/
@[simp]
theorem ghostMap_truncatedCoaction (n : S) (a : A) :
    ghostMap (Λ.truncatedCoaction S a) n =
      Λ.adams ((n : ℕ).toPNat (S.pos_of_mem n.property)) a := by
  rw [truncatedCoaction_apply, ghostMap_restrict, ← ghostComponent_coaction, ghostComponent_apply,
    ghostMap_apply]
  rfl

/-- The first coordinate of `s_S(a)` is `a`. -/
theorem coeff_one_truncatedCoaction (h : 1 ∈ S) (a : A) :
    (Λ.truncatedCoaction S a).coeff 1 = a := by
  rw [truncatedCoaction_apply, coeff_restrict_of_mem _ _ h, coeff_one_coaction]

/-- `F_{m/d}(s_m(a)) = s_d(ψ_{m/d}(a))`. -/
@[simp]
theorem divisorsFrobenius_truncatedCoaction (h : d ∈ divisors m) (a : A) :
    divisorsFrobenius h (Λ.truncatedCoaction (divisors m) a) =
      Λ.truncatedCoaction (divisors d)
        (Λ.adams ((m / d).toPNat (div_pos_of_mem_divisors h)) a) := by
  rw [divisorsFrobenius_apply, truncatedCoaction_apply, frobenius_restrict, restrict_restrict,
    truncatedCoaction_apply, coaction_adams, frobeniusEnd_apply, restrict_restrict]
  rfl

/-- `Λ`-maps commute with the sections `s_S`. -/
@[simp]
theorem _root_.TauCeti.ArithmeticLambdaHom.map_truncatedCoaction {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} (f : ArithmeticLambdaHom Λ Λ') (a : A) :
    map (f : A →+* B) (Λ.truncatedCoaction S a) = Λ'.truncatedCoaction S (f a) := by
  rw [truncatedCoaction_apply, map_restrict, f.map_coaction, truncatedCoaction_apply]

/-! ### The expansion of a truncated big Witt vector -/

variable (m) in
/-- The additive map `(a_d) ↦ ∑_{d ∣ m} V_{m/d}(s_d(a_d))`. -/
private def expansion : (divisors m →₀ A) →+ BigWittVector (divisors m) A :=
  Finsupp.liftAddHom fun d ↦
    (divisorsVerschiebung d.property).comp (Λ.truncatedCoaction (divisors d)).toAddMonoidHom

private theorem expansion_single (d : divisors m) (a : A) :
    Λ.expansion m (Finsupp.single d a) =
      divisorsVerschiebung d.property (Λ.truncatedCoaction (divisors d) a) :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The coordinate of `V_{m/d}(s_d(a))` of index `m / d` is `a`. -/
private theorem coeff_div_expansion_single (d : divisors m) (a : A) :
    (Λ.expansion m (Finsupp.single d a)).coeff (m / d) = a := by
  rw [expansion_single, coeff_div_divisorsVerschiebung,
    coeff_one_truncatedCoaction _ (one_mem_of_mem (mem_divisors_self (ne_zero_of_mem d.property)))]

/-- The coordinates of `V_{m/d}(s_d(a))` of index less than `m / d` vanish. -/
private theorem coeff_expansion_single_of_lt (d : divisors m) (a : A) {n : ℕ} (hn : n < m / d) :
    (Λ.expansion m (Finsupp.single d a)).coeff n = 0 := by
  by_cases hnm : n ∈ divisors m
  · rw [expansion_single, coeff_divisorsVerschiebung,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (pos_of_mem hnm) hn)]
  · exact coeff_eq_zero_of_notMem _ n hnm

private theorem expansion_injective : Function.Injective (Λ.expansion m) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  by_contra h0
  -- compare coordinates at `m / d`, for the largest `d` with `f d ≠ 0`
  obtain ⟨d, hd, hmax⟩ := f.support.exists_max_image (fun d ↦ (d : ℕ)) (by simpa using h0)
  have hm : m ≠ 0 := (mem_divisors.1 d.property).2
  have hle : divisors (m / d) ≤ divisors m :=
    divisors_le_divisors_of_dvd hm (Nat.div_dvd_of_dvd (mem_divisors.1 d.property).1)
  have hr : restrict hle (Λ.expansion m f) = restrict hle (Λ.expansion m (.single d (f d))) := by
    conv_lhs => rw [← f.sum_single, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_single_of_mem d hd fun e he hed ↦ (restrict_eq_zero_iff _).2 fun n hn ↦ ?_
    have hlt : (e : ℕ) < d := lt_of_le_of_ne (hmax e he) (Subtype.coe_ne_coe.2 hed)
    exact Λ.coeff_expansion_single_of_lt e _ <|
      (Nat.le_of_dvd (div_pos_of_mem_divisors d.property) (mem_divisors.1 hn).1).trans_lt <|
        (Nat.div_lt_div_left hm (mem_divisors.1 d.property).1 (mem_divisors.1 e.property).1).2 hlt
  rw [hf, map_zero, eq_comm, restrict_eq_zero_iff] at hr
  refine Finsupp.mem_support_iff.1 hd ?_
  rw [← Λ.coeff_div_expansion_single d (f d)]
  exact hr _ (mem_divisors_self (div_pos_of_mem_divisors d.property).ne')

/-- A coordinate of `x - y` vanishes if `x` and `y` agree in all coordinates dividing it. -/
private theorem coeff_sub_eq_zero {x y : BigWittVector S A} {n : ℕ}
    (h : ∀ i, i ∣ n → x.coeff i = y.coeff i) : (x - y).coeff n = 0 := by
  by_cases hn : n ∈ S
  swap
  · exact coeff_eq_zero_of_notMem _ n hn
  have hle : divisors n ≤ S := fun i hi ↦ S.mem_of_dvd hn (mem_divisors.1 hi).1
  refine (restrict_eq_zero_iff hle).1 ?_ n (mem_divisors_self (ne_zero_of_mem hn))
  rw [map_sub, sub_eq_zero]
  refine ext fun i ↦ ?_
  by_cases hi : i ∈ divisors n
  · rw [coeff_restrict_of_mem _ _ hi, coeff_restrict_of_mem _ _ hi, h i (mem_divisors.1 hi).1]
  · rw [coeff_eq_zero_of_notMem _ i hi, coeff_eq_zero_of_notMem _ i hi]

private theorem expansion_surjective : Function.Surjective (Λ.expansion m) := by
  -- an element whose coordinates of index less than `j` vanish is in the range, by descending
  -- induction on `j`
  suffices h : ∀ k j, m < j + k → ∀ x : BigWittVector (divisors m) A,
      (∀ n < j, x.coeff n = 0) → x ∈ (Λ.expansion m).range from
    fun x ↦ h (m + 1) 0 (by lia) x (by simp)
  intro k
  induction k with
  | zero =>
    intro j hj x hx
    have : x = 0 := ext fun n ↦ by
      rw [coeff_zero]
      by_cases hn : n ∈ divisors m
      · exact hx n ((Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.1 hn).2)
          (mem_divisors.1 hn).1).trans_lt hj)
      · exact x.coeff_eq_zero_of_notMem n hn
    exact this ▸ zero_mem _
  | succ k ih =>
    intro j hj x hx
    by_cases hjm : j ∈ divisors m
    swap
    · refine ih (j + 1) (by lia) x fun n hn ↦ ?_
      obtain hn | rfl := Nat.lt_succ_iff_lt_or_eq.1 hn
      · exact hx n hn
      · exact x.coeff_eq_zero_of_notMem _ hjm
    obtain ⟨hdvd, hm⟩ := mem_divisors.1 hjm
    let d : divisors m := ⟨m / j, mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdvd, hm⟩⟩
    have hd : m / d = j := Nat.div_div_self hdvd hm
    -- subtracting `V_j(s_d(x_j))` kills the coordinate of index `j`
    set y := Λ.expansion m (.single d (x.coeff j)) with hy
    have hxy : x - y ∈ (Λ.expansion m).range := by
      refine ih (j + 1) (by lia) _ fun n hn ↦ ?_
      obtain rfl | hn0 := n.eq_zero_or_pos
      · exact coeff_eq_zero_of_notMem _ 0 fun h0 ↦ (pos_of_mem h0).ne' rfl
      refine coeff_sub_eq_zero fun i hi ↦ ?_
      obtain hij | rfl := ((Nat.le_of_dvd hn0 hi).trans (Nat.lt_succ_iff.1 hn)).lt_or_eq
      · rw [hx i hij, hy, Λ.coeff_expansion_single_of_lt d _ (hd.symm ▸ hij)]
      · exact (hd ▸ Λ.coeff_div_expansion_single d (x.coeff i)).symm
    simpa using add_mem hxy (AddMonoidHom.mem_range.2 ⟨_, hy.symm⟩)

variable (m) in
/-- **The expansion of a truncated big Witt vector over a `Λ`-ring.** The additive isomorphism
sending a family `(a_d)_{d ∣ m}` of elements of `A` to `∑_{d ∣ m} V_{m/d}(s_d(a_d))`. The
coefficient `a_d` of a big Witt vector `x` is `(Λ.expansionEquiv m).symm x d`. -/
def expansionEquiv : (divisors m →₀ A) ≃+ BigWittVector (divisors m) A :=
  AddEquiv.ofBijective (Λ.expansion m) ⟨Λ.expansion_injective, Λ.expansion_surjective⟩

@[simp]
theorem expansionEquiv_single (d : divisors m) (a : A) :
    Λ.expansionEquiv m (Finsupp.single d a) =
      divisorsVerschiebung d.property (Λ.truncatedCoaction (divisors d) a) :=
  Λ.expansion_single d a

theorem expansionEquiv_apply (f : divisors m →₀ A) :
    Λ.expansionEquiv m f =
      f.sum fun d a ↦ divisorsVerschiebung d.property (Λ.truncatedCoaction (divisors d) a) :=
  Finsupp.liftAddHom_apply _ _

@[simp]
theorem expansionEquiv_symm_divisorsVerschiebung_truncatedCoaction (h : d ∈ divisors m) (a : A) :
    (Λ.expansionEquiv m).symm
        (divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a)) =
      Finsupp.single ⟨d, h⟩ a := by
  rw [AddEquiv.symm_apply_eq, expansionEquiv_single]

/-- To prove a property of all elements of `W_m(A)`, for a `Λ`-ring `A`, it suffices to prove it for
the elements `V_{m/d}(s_d(a))`, for zero and for sums. -/
@[elab_as_elim]
theorem divisors_induction_on {P : BigWittVector (divisors m) A → Prop}
    (x : BigWittVector (divisors m) A)
    (verschiebung : ∀ (d : ℕ) (h : d ∈ divisors m) (a : A),
      P (divisorsVerschiebung h (Λ.truncatedCoaction (divisors d) a)))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨f, rfl⟩ := (Λ.expansionEquiv m).surjective x
  induction f using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single d a => rw [expansionEquiv_single]; exact verschiebung d d.property a

end TauCeti.ArithmeticLambdaStructure
