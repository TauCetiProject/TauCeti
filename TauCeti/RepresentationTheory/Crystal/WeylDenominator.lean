/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Character
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# The Weyl denominator times the character of a finite normal crystal

Let `B` be a finite normal crystal over a finite reduced root datum, `Δ = ∏_{α > 0} (1 - e^{-α})`
the Weyl denominator and `J` the dot alternatization, `J(e^μ) = ∑_{w ∈ W} sgn(w) e^{w ⬝ μ}` with
`w ⬝ μ = w(μ + ρ) - ρ`. Since the character of `B` is Weyl invariant and `J(1) = Δ`,
`Δ · char B = ∑_{x ∈ B} J(e^{wt x})`.

The *dot string reflection* along a simple root `αᵢ` sends an element `x` with `εᵢ(x) ≠ 0` to the
element of its `i`-string whose raising length is `φᵢ(x) + 1`
(`TauCeti.NormalCrystal.dotStringReflection`). It is an involution on the elements with
`εᵢ ≠ 0`, and it moves the weight `μ` to `sᵢ ⬝ μ = sᵢ μ - αᵢ`, so it changes the sign of
`J(e^{wt x})`. Suppose that each element `x` killed by no raising operator comes with a simple
root `κ(x)` such that `e_{κ(x)} x` is defined and `κ` is constant along the part of the
`κ(x)`-string where raising is defined. Then the dot string reflections along `κ` cancel the terms
of all such elements in pairs, and only the highest elements survive
(`TauCeti.NormalCrystal.weylDenominator_mul_formalCharacter_of_isStringIndex`):

`Δ · char B = ∑_{x highest} J(e^{wt x})`.

For crystals of piecewise-linear paths the choice is the first wall of the shifted dominant chamber
that the path meets, which gives Littelmann's character formula
(`TauCeti.RepresentationTheory.LSPath.Crystal.Character`).

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, §9.
-/

public section

open AddMonoidAlgebra RootPairing

namespace TauCeti.NormalCrystal

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-! ### The dot string reflection -/

/-- The **dot string reflection** of `x` along the simple root `αᵢ`: the element of the `i`-string
of `x` whose raising length is `φᵢ(x) + 1`, obtained by raising `x` to the top of its string and
lowering `φᵢ(x) + 1` times. It is defined when `εᵢ(x) ≠ 0`; otherwise it returns `x`. -/
noncomputable def dotStringReflection (i : b.support) (x : B) : B :=
  ((c.eIter i (c.ε i x) x).bind (c.fIter i (c.φ i x + 1))).getD x

variable {c} {i : b.support} {x : B}

/-- The top of the `i`-string of `x`, and the dot string reflection as a lowering from it. -/
theorem exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection (hx : c.ε i x ≠ 0) :
    ∃ t, c.eIter i (c.ε i x) x = some t ∧
      c.fIter i (c.φ i x + 1) t = some (c.dotStringReflection i x) := by
  have htop : (c.eIter i (c.ε i x) x).isSome := c.isSome_eIter_iff.mpr le_rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp htop
  have hφt := c.φ_of_eIter_eq_some ht
  have hsome : (c.fIter i (c.φ i x + 1) t).isSome := c.isSome_fIter_iff.mpr (by omega)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨t, ht, ?_⟩
  rw [hy, dotStringReflection, ht, Option.bind_some, hy, Option.getD_some]

/-- The dot string reflection has raising length `φᵢ(x) + 1`. -/
theorem ε_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.ε i (c.dotStringReflection i x) = c.φ i x + 1 := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  have := c.ε_of_eIter_eq_some ht
  rw [c.ε_of_fIter_eq_some hy]
  omega

/-- The dot string reflection has lowering length `εᵢ(x) - 1`. -/
theorem φ_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.φ i (c.dotStringReflection i x) + 1 = c.ε i x := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  have h₁ := c.φ_of_eIter_eq_some ht
  have h₂ := c.φ_of_fIter_eq_some hy
  omega

/-- **The dot string reflection moves the weight by the dot action** `sᵢ ⬝ μ = sᵢ μ - αᵢ`. -/
theorem wt_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.wt (c.dotStringReflection i x) = P.reflection i (c.wt x) - P.root i := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  rw [c.wt_of_fIter_eq_some hy, c.wt_of_eIter_eq_some ht, RootPairing.reflection_apply]
  have h := c.φ_sub_ε i x
  rw [show P.toLinearMap (c.wt x) (P.coroot i) = P.coroot' i (c.wt x) from rfl] at h
  rw [← h, sub_smul]
  simp only [← natCast_zsmul, add_smul, one_smul]
  abel

/-- The dot string reflection is defined as raising from `x` when `φᵢ(x) + 1 ≤ εᵢ(x)`. -/
theorem eIter_eq_some_dotStringReflection (hx : c.ε i x ≠ 0) (h : c.φ i x + 1 ≤ c.ε i x) :
    c.eIter i (c.ε i x - (c.φ i x + 1)) x = some (c.dotStringReflection i x) := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  have hx' : c.fIter i (c.ε i x) t = some x := c.fIter_eq_some_iff.mpr ht
  rw [show c.ε i x = (c.φ i x + 1) + (c.ε i x - (c.φ i x + 1)) by omega, c.fIter_add, hy,
    Option.bind_some] at hx'
  rw [← c.fIter_eq_some_iff]
  convert hx' using 3

/-- The dot string reflection is defined as lowering from `x` when `εᵢ(x) ≤ φᵢ(x) + 1`. -/
theorem fIter_eq_some_dotStringReflection (hx : c.ε i x ≠ 0) (h : c.ε i x ≤ c.φ i x + 1) :
    c.fIter i (c.φ i x + 1 - c.ε i x) x = some (c.dotStringReflection i x) := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  have hx' : c.fIter i (c.ε i x) t = some x := c.fIter_eq_some_iff.mpr ht
  rw [show c.φ i x + 1 = c.ε i x + (c.φ i x + 1 - c.ε i x) by omega, c.fIter_add, hx',
    Option.bind_some] at hy
  exact hy

/-- **The dot string reflection is an involution** on the elements with `εᵢ ≠ 0`. -/
theorem dotStringReflection_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.dotStringReflection i (c.dotStringReflection i x) = x := by
  obtain ⟨t, ht, hy⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hx
  set y := c.dotStringReflection i x
  have hεy : c.ε i y = c.φ i x + 1 := ε_dotStringReflection hx
  have hφy : c.φ i y + 1 = c.ε i x := φ_dotStringReflection hx
  have hy0 : c.ε i y ≠ 0 := by omega
  obtain ⟨t', ht', hz⟩ := exists_eIter_eq_some_and_fIter_eq_some_dotStringReflection hy0
  have hty : c.eIter i (c.ε i y) y = some t := by
    rw [hεy]
    exact c.fIter_eq_some_iff.mp hy
  rw [hty, Option.some_inj] at ht'
  subst ht'
  rw [hφy, c.fIter_eq_some_iff.mpr ht, Option.some_inj] at hz
  exact hz.symm

/-! ### Cancellation along a string index -/

/-- A choice `κ` of a simple root for the elements of a crystal is a **string index** if every
element killed by no raising operator is assigned a root along which it can be raised, and the
assignment is unchanged by lowering along that root, and by raising along it as long as raising
is defined again. -/
structure IsStringIndex (κ : B → Option b.support) : Prop where
  /-- An element killed by no raising operator can be raised along its assigned root. -/
  exists_eq_some_of_e_ne_none : ∀ x, (∃ i, c.e i x ≠ none) → ∃ i, κ x = some i ∧ c.e i x ≠ none
  /-- Lowering along the assigned root keeps the assignment. -/
  eq_of_f_eq_some : ∀ {x y i}, κ x = some i → c.f i x = some y → κ y = some i
  /-- Raising along the assigned root keeps the assignment while raising is defined again. -/
  eq_of_e_eq_some : ∀ {x y i}, κ x = some i → c.e i x = some y → c.e i y ≠ none → κ y = some i

variable {κ : B → Option b.support}

/-- Iterated lowering along the assigned root keeps a string index. -/
theorem IsStringIndex.eq_of_fIter_eq_some (hκ : c.IsStringIndex κ) {x y : B} (hx : κ x = some i)
    {n : ℕ} (h : c.fIter i n x = some y) : κ y = some i := by
  induction n generalizing x with
  | zero =>
    rw [c.fIter_zero, Option.some_inj] at h
    exact h ▸ hx
  | succ n ih =>
    rw [c.fIter_succ] at h
    obtain ⟨x', hx', h'⟩ := Option.bind_eq_some_iff.mp h
    exact ih (hκ.eq_of_f_eq_some hx hx') h'

/-- Iterated raising along the assigned root keeps a string index while raising is defined
again at the end. -/
theorem IsStringIndex.eq_of_eIter_eq_some (hκ : c.IsStringIndex κ) {x y : B} (hx : κ x = some i)
    {n : ℕ} (h : c.eIter i n x = some y) (hy : c.ε i y ≠ 0) : κ y = some i := by
  induction n generalizing x with
  | zero =>
    rw [c.eIter_zero, Option.some_inj] at h
    exact h ▸ hx
  | succ n ih =>
    rw [c.eIter_succ] at h
    obtain ⟨x', hx', h'⟩ := Option.bind_eq_some_iff.mp h
    have hε := c.ε_of_eIter_eq_some h'
    exact ih (hκ.eq_of_e_eq_some hx hx' (c.e_ne_none_iff.mpr (by omega))) h'

/-- A string index is unchanged by the dot string reflection along the assigned root. -/
theorem IsStringIndex.dotStringReflection (hκ : c.IsStringIndex κ) (hx : κ x = some i)
    (hε : c.ε i x ≠ 0) : κ (c.dotStringReflection i x) = some i := by
  by_cases h : c.ε i x ≤ c.φ i x + 1
  · exact hκ.eq_of_fIter_eq_some hx (fIter_eq_some_dotStringReflection hε h)
  · refine hκ.eq_of_eIter_eq_some hx (eIter_eq_some_dotStringReflection hε (by omega)) ?_
    rw [ε_dotStringReflection hε]
    omega

variable [Finite ι] [P.IsReduced] [Fintype P.weylGroup]

/-- The dot alternatization changes sign under the dot action of a simple reflection. -/
private theorem dotAlternatization_single_reflection_sub_root (μ : X) :
    dotAlternatization P b (single (P.reflection i μ - P.root i) 1) =
      -dotAlternatization P b (single μ 1) := by
  rw [← dotAlternatization_single_neg_root_mul P b i.property (single μ 1),
    mapDomainRingEquiv_single, single_mul_single, mul_one, neg_add_eq_sub]
  rfl

variable [Fintype B]

open Finset in
/-- **The dot string reflections cancel the non-highest elements**: if `κ` is a string index, the
terms `J(e^{wt x})` of the elements killed by no raising operator sum to zero. -/
theorem sum_dotAlternatization_single_eq_zero_of_isStringIndex (hκ : c.IsStringIndex κ) :
    ∑ x ∈ univ.filter (fun x ↦ ∃ i, c.e i x ≠ none),
      dotAlternatization P b (single (c.wt x) 1) = 0 := by
  classical
  choose g hg using hκ.exists_eq_some_of_e_ne_none
  have hmem {x} (hx : x ∈ univ.filter (fun x ↦ ∃ i, c.e i x ≠ none)) :
      ∃ i, c.e i x ≠ none := (mem_filter.mp hx).2
  have hε {x} (hx : x ∈ univ.filter (fun x ↦ ∃ i, c.e i x ≠ none)) :
      c.ε (g x (hmem hx)) x ≠ 0 := c.e_ne_none_iff.mp (hg x (hmem hx)).2
  refine sum_involution (fun x hx ↦ c.dotStringReflection (g x (hmem hx)) x)
    (fun x hx ↦ ?_) (fun x hx hne heq ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [wt_dotStringReflection (hε hx), dotAlternatization_single_reflection_sub_root,
      add_neg_cancel]
  · have h := wt_dotStringReflection (hε hx)
    rw [heq] at h
    have hneg : dotAlternatization P b (single (c.wt x) 1) =
        -dotAlternatization P b (single (c.wt x) 1) := by
      conv_lhs => rw [h]
      exact dotAlternatization_single_reflection_sub_root _
    exact hne (self_eq_neg.mp hneg)
  · refine mem_filter.mpr ⟨mem_univ _, g x (hmem hx), c.e_ne_none_iff.mpr ?_⟩
    rw [ε_dotStringReflection (hε hx)]
    omega
  · have hy := hκ.dotStringReflection (hg x (hmem hx)).1 (hε hx)
    have hi : ∀ h, g (c.dotStringReflection (g x (hmem hx)) x) h = g x (hmem hx) := fun h ↦ by
      have := (hg _ h).1
      rw [hy] at this
      exact (Option.some_inj.mp this).symm
    rw [hi]
    exact dotStringReflection_dotStringReflection (hε hx)

open Finset in
/-- **The Weyl denominator times the character of a finite normal crystal with a string index** is
the sum of the dot alternatizations of the weights of its highest elements:

`Δ · char B = ∑_{x highest} J(e^{wt x})`. -/
theorem weylDenominator_mul_formalCharacter_of_isStringIndex (hκ : c.IsStringIndex κ) :
    weylDenominator P b * c.formalCharacter =
      ∑ x ∈ univ.filter (fun x ↦ ∀ i, c.e i x = none),
        dotAlternatization P b (single (c.wt x) 1) := by
  classical
  have hJ : weylDenominator P b * c.formalCharacter =
      ∑ x, dotAlternatization P b (single (c.wt x) 1) := calc
    _ = c.formalCharacter * dotAlternatization P b 1 := by rw [dotAlternatization_one, mul_comm]
    _ = dotAlternatization P b (c.formalCharacter * 1) :=
      (dotAlternatization_mul_of_isWeylInvariant P b c.isWeylInvariant_formalCharacter 1).symm
    _ = _ := by rw [mul_one, formalCharacter_def, map_sum]
  rw [hJ, ← sum_filter_add_sum_filter_not univ (fun x ↦ ∀ i, c.e i x = none),
    show (univ.filter fun x ↦ ¬ ∀ i, c.e i x = none) =
      univ.filter (fun x ↦ ∃ i, c.e i x ≠ none) by simp only [not_forall],
    c.sum_dotAlternatization_single_eq_zero_of_isStringIndex hκ, add_zero]

end TauCeti.NormalCrystal
