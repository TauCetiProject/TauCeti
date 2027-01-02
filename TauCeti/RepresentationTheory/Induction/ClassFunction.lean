/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
-- The translation action `g • (x : G ⧸ S)` occurs in the statements about which summands vanish.
public import Mathlib.GroupTheory.GroupAction.Quotient
-- `Subgroup.mk_mulEquiv_out_bijective` gives the finite index in the statement of
-- `Subgroup.indClassFun_mulEquiv`.
public import TauCeti.GroupTheory.Coset.Basic
-- Non-public: `TauCeti.smul_quotientGroup_mk_eq_self_iff` is used only inside a proof.
import TauCeti.GroupTheory.QuotientGroup.Basic
-- Non-public: `QuotientGroup.quotientEquivQuotientMapOfLE` reindexes a coset sum inside a proof.
import TauCeti.GroupTheory.QuotientGroup.ThirdIso

/-!
# The induced class function

Induction of representations along a finite-index subgroup `S ≤ G` sends a character of `S` to a
character of `G`, by the coset-representative formula
`TauCeti.character_indFDRep_sum_quotient`.  That formula makes sense for an arbitrary function on
`S`, and this file takes it as the definition of the **induced class function**
`Subgroup.indClassFun`.  It is the linearization of induction on characters, and the map that turns
the restriction/induction pair into an adjoint pair on class functions.

Nothing here mentions a representation, so the file sits below
`TauCeti.RepresentationTheory.Induction.Character`, which imports it to identify the induced
character with the induced class function of a character (`Subgroup.indClassFun_ofFDRep_character`)
and to deduce `TauCeti.character_ind` from `Subgroup.indClassFun_eq_natCard_inv_mul_sum`.

## Main definitions

* `Function.indTerm f g x`: the summand attached to a representative `x`, namely `f (x⁻¹ g x)`
  when `x⁻¹ g x` lies in the subgroup and `0` otherwise.  It is the summand of the
  induced-character formula too, which the character file uses at `f = ρ.character`, together
  with the coset-invariance lemma `Function.indTerm_eq_of_mk_eq` and the evaluations
  `Function.indTerm_conj` and `Function.indTerm_one`.
* `Subgroup.indClassFun S f`: the function `G → k` obtained from `f : S → k` by summing `f` over
  those left coset representatives that conjugate `g` into `S`.  There is no division by `|S|`,
  so it needs no invertibility hypothesis and no more than an additive commutative monoid of
  coefficients.
* `Subgroup.indClassFunAddHom S`: the same construction packaged as an additive map
  `(S → k) →+ (G → k)`, which is what lets a property be propagated through the additive
  generation of an `AddSubgroup` of functions.
* `Subgroup.indClassFunction S`: the same construction packaged as a `k`-linear map
  `ClassFunction k S →ₗ[k] ClassFunction k G`.

## Main statements

* `Function.indTerm_eq_zero_of_smul_mk_ne` and
  `Subgroup.indClassFun_eq_sum_of_smul_eq_self_mem`: only the cosets `g` fixes contribute, so the
  coset sum may be taken over any finite set of cosets containing the fixed ones.  This is what
  turns the formula into a finite explicit computation for a concrete group.
* `Subgroup.indClassFun_apply_of_notMem`: induction from a normal subgroup is supported on the
  subgroup.
* `Subgroup.indClassFun_apply_eq_zero_of_forall_conj_notMem`: induction of a function vanishing off
  a set `A` vanishes at every element no conjugate of which lies in `A`.
* `Function.indTerm_eq_of_mk_eq_of_conj`: a summand depends only on its coset representative when
  the inducing function is invariant under conjugation in the subgroup.
* `Subgroup.indClassFun_conj` and `Subgroup.indClassFun_mem_classFunction`: induction preserves
  conjugation invariance over additive coefficients and sends class functions to class functions.
* `Subgroup.indClassFun_bot`: induction from the trivial subgroup is supported at the identity.
* `Subgroup.indClassFun_top` and `Subgroup.indClassFun_indClassFun_subgroupOf`: for
  conjugation-invariant inducing functions, induction from `⊤` is the identity, and induction is
  transitive along `L ≤ T ≤ G`.
* `Subgroup.indClassFun_mulEquiv`: induction of conjugation-invariant functions is natural under a
  group isomorphism carrying one finite-index subgroup onto another.
* `Subgroup.indClassFun_map_mk'`: induction of conjugation-invariant functions commutes with
  inflation from a quotient by a normal subgroup contained in the inducing subgroup.
* `Subgroup.natCard_nsmul_indClassFun`: for a conjugation-invariant function `f`, the additive
  group-sum form `|S| • (Ind f)(g) = ∑_{x ∈ G} f(x⁻¹gx)`, and its averaged corollary
  `Subgroup.indClassFun_eq_natCard_inv_mul_sum`.
* `Subgroup.indClassFun_comp_subtype_apply_of_normal`: inducing the restriction of a
  conjugation-invariant function to a normal subgroup multiplies it by the index on the subgroup
  and gives zero outside it.
* `Subgroup.indClassFun_comp_subtype_smul`: the **projection formula**,
  `Ind_S^G ((Res_S f) • ψ) = f • Ind_S^G ψ` for a conjugation-invariant scalar function `f`
  and a function `ψ` with additive coefficients. `Subgroup.indClassFun_comp_subtype_mul`
  specializes it to multiplication by a class function, and `Subgroup.indicator_indClassFun` to
  truncation to a conjugation-invariant set.

Frobenius reciprocity for class functions, `⟨Ind f, h⟩_G = ⟨f, Res h⟩_S`, is
`TauCeti.frobenius_reciprocity_classFunction`; it needs the pairing, so it lives with the other
reciprocities in `TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity`.

## Implementation notes

The definition sums over `Quotient.out` representatives of `G ⧸ S`, so it literally matches
`TauCeti.character_indFDRep_sum_quotient`.  For a general `f` the individual summands depend on
that choice of representatives; being a class function is a sufficient condition for them not to,
and that is what `Subgroup.indClassFun_mem_classFunction` extracts, in the form of conjugation
invariance of the total sum. Additivity and commutation with constant scalars hold for arbitrary
inducing functions.

`Function.indTerm` and the lemmas that evaluate it are shared, not internal to this file:
`TauCeti.RepresentationTheory.Induction.Character` sums it over right cosets and
`TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity` sums it over all of `G`.
`Function.indTerm_eq_of_mk_eq_of_conj` gives representative independence for explicitly
conjugation-invariant functions over coefficients with zero; `Function.indTerm_eq_of_mk_eq`
specializes it to class functions.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.2.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 5.
-/

public section

open TauCeti

universe u v

variable {k : Type u} {G : Type v} [Group G] {S : Subgroup G}

namespace Function

section Zero

variable [Zero k]

open scoped Classical in
/-- The summand of the induced class function attached to a representative `x`: the value of `f`
at `x⁻¹ * g * x` when that element lies in the subgroup, and `0` otherwise.

Specialized to the character of a representation of `S` this is the summand of the
induced-character formula `TauCeti.character_indFDRep_sum_quotient`. -/
noncomputable def indTerm (f : S → k) (g x : G) : k :=
  if h : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, h⟩ else 0

open scoped Classical in
/-- The defining case split of `Function.indTerm`. -/
theorem indTerm_apply (f : S → k) (g x : G) :
    indTerm f g x = if h : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, h⟩ else 0 :=
  (rfl)

/-- **A summand vanishes unless `g` fixes the coset of its representative.**  The conjugate
`x⁻¹ g x` lies in `S` exactly when `g • xS = xS`, so only the fixed cosets contribute to
`Subgroup.indClassFun`. -/
theorem indTerm_eq_zero_of_smul_mk_ne (f : S → k) {g x : G}
    (h : g • (x : G ⧸ S) ≠ (x : G ⧸ S)) : indTerm f g x = 0 := by
  classical
  rw [indTerm, dite_eq_right fun hx => h (smul_quotientGroup_mk_eq_self_iff S g x |>.2 hx)]

/-- Conjugating the argument of the summand translates the representative. -/
theorem indTerm_conj (f : S → k) (g x c : G) :
    indTerm f (c * g * c⁻¹) x = indTerm f g (c⁻¹ * x) := by
  classical
  have h : x⁻¹ * (c * g * c⁻¹) * x = (c⁻¹ * x)⁻¹ * g * (c⁻¹ * x) := by group
  simp only [indTerm, h]

open scoped Classical in
/-- The value of the summand at the identity representative. -/
theorem indTerm_one (f : S → k) (g : G) :
    indTerm f g 1 = if h : g ∈ S then f ⟨g, h⟩ else 0 := by
  simp [indTerm]

/-- **A conjugation-invariant summand depends only on the left coset of its representative.**
This form of `Function.indTerm_eq_of_mk_eq` needs only a zero in the coefficients and an explicit
conjugation-invariance hypothesis on `f`. -/
theorem indTerm_eq_of_mk_eq_of_conj (f : S → k)
    (hf : ∀ y s : S, f (s * y * s⁻¹) = f y) (g x y : G)
    (hxy : (QuotientGroup.mk x : G ⧸ S) = QuotientGroup.mk y) :
    indTerm f g x = indTerm f g y := by
  have hs : x⁻¹ * y ∈ S := QuotientGroup.leftRel_apply.mp (Quotient.exact' hxy)
  let s : S := ⟨x⁻¹ * y, hs⟩
  have hy : x * (s : G) = y := by simp [s]
  rw [← hy]
  classical
  by_cases hx : x⁻¹ * g * x ∈ S
  · have hxs : (x * (s : G))⁻¹ * g * (x * s) ∈ S := by
      simpa [mul_assoc] using S.mul_mem (S.mul_mem (S.inv_mem s.property) hx) s.property
    rw [indTerm, dite_eq_left hx, indTerm, dite_eq_left hxs]
    have helem : (⟨(x * (s : G))⁻¹ * g * (x * s), hxs⟩ : S) =
        s⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * s⁻¹⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
      group
    rw [helem, hf ⟨x⁻¹ * g * x, hx⟩ s⁻¹]
  · have hxs : (x * (s : G))⁻¹ * g * (x * s) ∉ S := by
      intro h
      exact hx (by
          simpa [mul_assoc] using S.mul_mem (S.mul_mem s.property h) (S.inv_mem s.property))
    rw [indTerm, dite_eq_right hx, indTerm, dite_eq_right hxs]

private theorem indTerm_zero (g x : G) :
    indTerm (S := S) (0 : S → k) g x = 0 := by
  classical
  by_cases h : x⁻¹ * g * x ∈ S <;> simp [indTerm, h]

end Zero

end Function

section AddCommMonoid

variable [AddCommMonoid k]

namespace Function

private theorem indTerm_add (f₁ f₂ : S → k) (g x : G) :
    indTerm (f₁ + f₂) g x = indTerm f₁ g x + indTerm f₂ g x := by
  classical
  by_cases h : x⁻¹ * g * x ∈ S <;> simp [indTerm, h]

end Function

namespace Subgroup

open scoped Classical in
/-- **The induced class function.**  For `f : S → k` and `g : G`, sum `f (t⁻¹ g t)` over those
left coset representatives `t` of `S` in `G` with `t⁻¹ g t ∈ S`.

The sum has no division by `|S|`, so the definition needs nothing of the coefficients beyond
addition; the averaged group-sum form is `Subgroup.indClassFun_eq_natCard_inv_mul_sum`.  On a
character it is the character of the induced representation, by
`Subgroup.indClassFun_ofFDRep_character`.

The representatives are the fixed `Quotient.out` ones, so this is a function of `f` alone; and for a
conjugation-invariant `f` the individual summands, and hence the sum, are independent of the
representatives chosen.  `Subgroup.indClassFunction` is the bundled form on
`TauCeti.ClassFunction k S`, and is the canonical API. -/
noncomputable def indClassFun (S : Subgroup G) [S.FiniteIndex] (f : S → k) :
    G → k := fun g =>
  letI := Fintype.ofFinite (G ⧸ S)
  ∑ t : G ⧸ S, Function.indTerm f g (Quotient.out t)

open scoped Classical in
/-- The defining coset sum of `Subgroup.indClassFun`. -/
theorem indClassFun_apply (S : Subgroup G) [S.FiniteIndex] (f : S → k) (g : G) :
    indClassFun S f g =
      letI := Fintype.ofFinite (G ⧸ S)
      ∑ t : G ⧸ S,
        if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S then
          f ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩
        else 0 :=
  (rfl)

/-- Evaluating an induced class function at `1` multiplies `f 1` by the subgroup index
`[G : S]`. -/
@[simp]
theorem indClassFun_apply_one (S : Subgroup G) [S.FiniteIndex] (f : S → k) :
    indClassFun S f 1 = S.index • f 1 := by
  classical
  -- Match the `Fintype.ofFinite (G ⧸ S)` instance used inside `indClassFun_apply`.
  let _ := Fintype.ofFinite (G ⧸ S)
  have h1 : (⟨1, S.one_mem⟩ : S) = 1 := rfl
  simp [indClassFun_apply, h1, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- **The induced class function is a sum over the cosets that `g` fixes.**  The summand attached
to any other coset vanishes (`Function.indTerm_eq_zero_of_smul_mk_ne`), so summing over a finite
set `T` of cosets that contains every fixed one already gives the whole sum.  In practice `T` is
the set of fixed cosets itself, which for a concrete group is a short explicit list. -/
theorem indClassFun_eq_sum_of_smul_eq_self_mem (S : Subgroup G) [S.FiniteIndex]
    (f : S → k) (g : G) (T : Finset (G ⧸ S)) (hT : ∀ t : G ⧸ S, g • t = t → t ∈ T) :
    indClassFun S f g = ∑ t ∈ T, Function.indTerm f g (Quotient.out t) := by
  let := Fintype.ofFinite (G ⧸ S)
  refine ((Finset.sum_subset (Finset.subset_univ T) fun t _ ht => ?_).trans rfl).symm
  refine Function.indTerm_eq_zero_of_smul_mk_ne f fun hfix => ht (hT t ?_)
  rwa [QuotientGroup.out_eq'] at hfix

/-- **An induced class function from a normal subgroup vanishes off the subgroup.**  For `g ∉ S`
no conjugate `t⁻¹ g t` lies in the normal subgroup `S`, so every summand of the coset formula is
zero. -/
theorem indClassFun_apply_of_notMem (S : Subgroup G) [S.FiniteIndex] [S.Normal] (f : S → k)
    {g : G} (hg : g ∉ S) : indClassFun S f g = 0 := by
  let := Fintype.ofFinite (G ⧸ S)
  refine Finset.sum_eq_zero fun t _ => Function.indTerm_eq_zero_of_smul_mk_ne f fun ht => hg ?_
  have hconj := (TauCeti.smul_quotientGroup_mk_eq_self_iff S g t.out).mp ht
  simpa [mul_assoc] using ‹S.Normal›.conj_mem _ hconj t.out

/-- **Induction is supported on the conjugates of the support.**  If `f` vanishes at the points of
`S` outside a set `A`, then `Ind_S^G f` vanishes at every `g` no conjugate of which lies in `A`:
each summand of the coset formula is `0` or a value of `f` at a conjugate of `g`. -/
theorem indClassFun_apply_eq_zero_of_forall_conj_notMem (S : Subgroup G) [S.FiniteIndex]
    {A : Set G} {f : S → k} (hf : ∀ s : S, (s : G) ∉ A → f s = 0) {g : G}
    (hg : ∀ x : G, x⁻¹ * g * x ∉ A) : indClassFun S f g = 0 := by
  classical
  rw [indClassFun_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs
  · exact hf _ (hg _)
  · rfl

/-! ### Additivity -/

/-- Induction of functions commutes with every additive map of coefficients. The coset formula
uses only addition and zero, so no characteristic or invertibility hypothesis is needed. -/
@[simp]
theorem indClassFun_comp (S : Subgroup G) [S.FiniteIndex] {k' : Type*}
    [AddCommMonoid k'] (φ : k →+ k') (f : S → k) :
    indClassFun S (φ ∘ f) = φ ∘ indClassFun S f := by
  classical
  funext g
  simp only [indClassFun_apply, Function.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp

/-- Induction of functions kills the zero function. -/
@[simp]
theorem indClassFun_zero (S : Subgroup G) [S.FiniteIndex] :
    indClassFun S (0 : S → k) = 0 := by
  funext g
  simp [indClassFun, Function.indTerm_zero]

/-- Induction of functions is additive. -/
@[simp]
theorem indClassFun_add (S : Subgroup G) [S.FiniteIndex] (f₁ f₂ : S → k) :
    indClassFun S (f₁ + f₂) = indClassFun S f₁ + indClassFun S f₂ := by
  funext g
  simp [indClassFun, Function.indTerm_add, Finset.sum_add_distrib]

/-- **Induction of functions on a finite-index subgroup, as an additive map.**  It is
`Subgroup.indClassFun` bundled by the two lemmas above, which is what lets a property be propagated
through the additive generation of an `AddSubgroup` of functions; `Subgroup.indClassFunction` is
the finer bundling, as a `k`-linear map on class functions. -/
noncomputable def indClassFunAddHom (S : Subgroup G) [S.FiniteIndex] :
    (S → k) →+ (G → k) where
  toFun := indClassFun S
  map_zero' := indClassFun_zero S
  map_add' := indClassFun_add S

@[simp]
theorem indClassFunAddHom_apply (S : Subgroup G) [S.FiniteIndex] (ψ : S → k) :
    indClassFunAddHom S ψ = indClassFun S ψ :=
  (rfl)

/-- Induction commutes with any scalar action preserving zero and addition. In particular,
this applies to module coefficients without requiring multiplication on the coefficients. -/
@[simp]
theorem indClassFun_smul (S : Subgroup G) [S.FiniteIndex] {R : Type*}
    [DistribSMul R k] (c : R) (f : S → k) :
    indClassFun S (c • f) = c • indClassFun S f :=
  indClassFun_comp S (DistribSMul.toAddMonoidHom k c) f

/-! ### The projection formula -/

/-- **The projection formula with additive coefficients.** A conjugation-invariant scalar
function can act on an induced function either before or after induction. The coefficient type
needs only addition and a distributive scalar action; the inducing function `ψ` is arbitrary. -/
@[simp]
theorem indClassFun_comp_subtype_smul (S : Subgroup G) [S.FiniteIndex]
    {R : Type*} [DistribSMul R k] {f : G → R}
    (hf : ∀ g c, f (c * g * c⁻¹) = f g) (ψ : S → k) :
    indClassFun S ((fun s : S => f s) • ψ) = f • indClassFun S ψ := by
  classical
  funext g
  simp only [indClassFun, Pi.smul_apply', Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hconj : f (t.out⁻¹ * g * t.out) = f g := by
    simpa using hf g t.out⁻¹
  by_cases h : t.out⁻¹ * g * t.out ∈ S <;> simp [Function.indTerm, h, hconj]

/-- **Truncation commutes with induction.** For a conjugation-invariant subset `A` of `G`, setting
`Ind_S^G f` to zero outside `A` is inducing the function `f` set to zero outside `A ∩ S`. -/
theorem indicator_indClassFun (S : Subgroup G) [S.FiniteIndex] {A : Set G}
    (hA : ∀ g c, c * g * c⁻¹ ∈ A ↔ g ∈ A) (f : S → k) :
    A.indicator (indClassFun S f) = indClassFun S (((↑) ⁻¹' A : Set S).indicator f) := by
  classical
  have h {X : Type v} (B : Set X) (φ : X → k) :
      B.indicator φ = (fun x ↦ if x ∈ B then 1 else 0 : X → ℕ) • φ := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [h, h, ← indClassFun_comp_subtype_smul S fun g c ↦ by simp only [hA]]
  simp only [Set.mem_preimage]

/-! ### Conjugation invariance and transitivity -/

/-- Induction preserves conjugation invariance over any additive commutative monoid. -/
@[simp]
theorem indClassFun_conj (S : Subgroup G) [S.FiniteIndex] {f : S → k}
    (hf : ∀ y s, f (s * y * s⁻¹) = f y) (g c : G) :
    indClassFun S f (c * g * c⁻¹) = indClassFun S f g := by
  let := Fintype.ofFinite (G ⧸ S)
  calc indClassFun S f (c * g * c⁻¹)
      = ∑ t : G ⧸ S, Function.indTerm f g (c⁻¹ * Quotient.out t) := by
        simp only [indClassFun, Function.indTerm_conj]
    _ = indClassFun S f g :=
        Fintype.sum_equiv (MulAction.toPerm c⁻¹) _ _ fun t =>
          Function.indTerm_eq_of_mk_eq_of_conj f hf _ _ _ (QuotientGroup.mk_out_smul _ t).symm

/-- **Induction from the whole group is the identity**, read along `⊤ ≃ G`: the quotient by `⊤`
has a single coset. The inducing function need only be conjugation invariant, and the
coefficients need only form an additive commutative monoid. -/
@[simp]
theorem indClassFun_top {f : (⊤ : Subgroup G) → k}
    (hf : ∀ y s, f (s * y * s⁻¹) = f y) (g : G) :
    indClassFun ⊤ f g = f ⟨g, mem_top g⟩ := by
  let := Fintype.ofFinite (G ⧸ (⊤ : Subgroup G))
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  rw [indClassFun, Fintype.sum_subsingleton _ (QuotientGroup.mk 1),
    Function.indTerm_eq_of_mk_eq_of_conj f hf g _ 1 (Subsingleton.elim _ _), Function.indTerm_one,
    dite_eq_left (mem_top g)]

open scoped Classical in
/-- Induction from the trivial subgroup is supported at the identity, where its value is
`|G|` times the value of the inducing function. -/
@[simp]
theorem indClassFun_bot [Finite G] (f : (⊥ : Subgroup G) → k) (g : G) :
    indClassFun ⊥ f g = if g = 1 then Nat.card G • f 1 else 0 := by
  let := Fintype.ofFinite (G ⧸ (⊥ : Subgroup G))
  have hcard : Fintype.card (G ⧸ (⊥ : Subgroup G)) = Nat.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  have hf (x : (⊥ : Subgroup G)) : f x = f 1 :=
    congrArg f (Subsingleton.elim _ _)
  have hconj (x : G) : x⁻¹ * g * x = 1 ↔ g = 1 := by
    simpa only [inv_inv] using (conj_eq_one_iff (a := x⁻¹) (b := g))
  by_cases hg : g = 1 <;> simp [indClassFun_apply, hconj, hg, hf, hcard]

open scoped Classical in
/-- **Transitivity of induction.**  For subgroups `L ≤ T` with `L` of finite index, inducing a
conjugation-invariant function of `L` first to `T` and then to `G` is inducing it directly to `G`:
`Ind_T^G (Ind_L^T f) = Ind_L^G f`.  The intermediate step induces from `L` read as the subgroup
`L.subgroupOf T` of `T`, with `Subgroup.subgroupOfEquivOfLe` identifying the two.  That `T` has
finite index too follows from `L ≤ T` (`Subgroup.finiteIndex_of_le`), so it is not assumed.

Only an additive commutative monoid of coefficients is needed. -/
theorem indClassFun_indClassFun_subgroupOf (L : Subgroup G) {T : Subgroup G}
    (hLT : L ≤ T) [L.FiniteIndex]
    {f : L → k} (hf : ∀ y s, f (s * y * s⁻¹) = f y) :
    haveI := finiteIndex_of_le hLT
    indClassFun T (indClassFun (L.subgroupOf T) fun x => f
      (subgroupOfEquivOfLe hLT x)) =
      indClassFun L f := by
  have := finiteIndex_of_le hLT
  funext g
  let := Fintype.ofFinite (G ⧸ T)
  let := Fintype.ofFinite (T ⧸ L.subgroupOf T)
  let := Fintype.ofFinite (G ⧸ L)
  -- At a fixed outer representative `x`, the summand of `Ind_T^G` is the inner coset sum.
  have hinner (x : G) : Function.indTerm (indClassFun (L.subgroupOf T)
      fun y => f (subgroupOfEquivOfLe hLT y)) g x =
      ∑ s : T ⧸ L.subgroupOf T, Function.indTerm f g (x * (s.out : T)) := by
    by_cases hx : x⁻¹ * g * x ∈ T
    · rw [Function.indTerm, dite_eq_left hx, indClassFun]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconj : ((s.out⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * s.out : T) : G) =
          (x * (s.out : T))⁻¹ * g * (x * (s.out : T)) := by
        simp only [coe_mul, coe_inv]
        group
      by_cases hs : (x * (s.out : T))⁻¹ * g * (x * (s.out : T)) ∈ L
      · have hs' : s.out⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * s.out ∈ L.subgroupOf T := by
          rwa [mem_subgroupOf, hconj]
        rw [Function.indTerm, dite_eq_left hs', Function.indTerm, dite_eq_left hs]
        exact congrArg f (Subtype.ext hconj)
      · have hs' : s.out⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * s.out ∉ L.subgroupOf T := by
          rwa [mem_subgroupOf, hconj]
        rw [Function.indTerm, dite_eq_right hs', Function.indTerm, dite_eq_right hs]
    · -- If `x⁻¹ g x ∉ T`, no conjugate `(x s)⁻¹ g (x s)` with `s ∈ T` lies in `L ≤ T`.
      rw [Function.indTerm, dite_eq_right hx]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      have hs : (x * (s.out : T))⁻¹ * g * (x * (s.out : T)) ∉ L := fun h => hx <| by
        have := T.mul_mem (T.mul_mem (s.out : T).property (hLT h)) (T.inv_mem (s.out : T).property)
        simpa [mul_assoc] using this
      rw [Function.indTerm, dite_eq_right hs]
  calc indClassFun T _ g
      = ∑ t : G ⧸ T, ∑ s : T ⧸ L.subgroupOf T, Function.indTerm f g (t.out * (s.out : T)) :=
        Finset.sum_congr rfl fun t _ => hinner t.out
    _ = indClassFun L f g := by
        rw [indClassFun, ← (mk_out_mul_out_bijective hLT).sum_comp
          (fun q : G ⧸ L => Function.indTerm f g q.out), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        exact Function.indTerm_eq_of_mk_eq_of_conj f hf _ _ _ (Quotient.out_eq' _).symm

/-- **Induction is natural under group isomorphisms.** If `φ : G ≃* G'` carries the
finite-index subgroup `S` onto `S'`, then inducing a conjugation-invariant function `f'` of `S'`
and reading the result along `φ` is inducing the pullback of `f'` along `φ`. The subgroup `S'`
then has finite index too. Only an additive commutative monoid of coefficients is needed. -/
theorem indClassFun_mulEquiv (S : Subgroup G) [S.FiniteIndex] {G' : Type*} [Group G']
    {S' : Subgroup G'} (φ : G ≃* G') (hφ : ∀ g, φ g ∈ S' ↔ g ∈ S) {f' : S' → k}
    (hf' : ∀ y s, f' (s * y * s⁻¹) = f' y) (g : G) :
    haveI : S'.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ S'
      (Finite.of_surjective _ (Subgroup.mk_mulEquiv_out_bijective φ hφ).surjective)
    Subgroup.indClassFun S' f' (φ g) =
      Subgroup.indClassFun S (fun s => f' ⟨φ s, (hφ s).2 s.property⟩) g := by
  classical
  have hb := Subgroup.mk_mulEquiv_out_bijective φ hφ
  have : S'.FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient _ _ S' (Finite.of_surjective _ hb.surjective)
  let := Fintype.ofFinite (G ⧸ S)
  let := Fintype.ofFinite (G' ⧸ S')
  -- Reindex the coset sum over `G' ⧸ S'` along the transversal `q ↦ φ q.out`.
  simp only [Subgroup.indClassFun]
  rw [← hb.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Function.indTerm_eq_of_mk_eq_of_conj f' hf' _ _ _ (QuotientGroup.out_eq' _)]
  have hconj : (φ q.out)⁻¹ * φ g * φ q.out = φ (q.out⁻¹ * g * q.out) := by simp
  simp only [Function.indTerm_apply, hconj, hφ]

/-- **Induction commutes with inflation.** For a normal subgroup `N` contained in a finite-index
subgroup `H`, inducing a conjugation-invariant function `f` from the image of `H` in `G ⧸ N` and
then inflating to `G` is inducing the inflation of `f` from `H`. Only an additive commutative
monoid of coefficients is needed. -/
theorem indClassFun_map_mk' (H N : Subgroup G) [H.FiniteIndex] [N.Normal] (hNH : N ≤ H)
    {f : H.map (QuotientGroup.mk' N) → k} (hf : ∀ y s, f (s * y * s⁻¹) = f y) :
    haveI : (H.map (QuotientGroup.mk' N)).FiniteIndex :=
      FiniteIndex.map_of_surjective H (QuotientGroup.mk'_surjective N)
    (Subgroup.indClassFun (H.map (QuotientGroup.mk' N)) f) ∘ QuotientGroup.mk' N =
      H.indClassFun (f ∘ (QuotientGroup.mk' N).subgroupMap H) := by
  classical
  have : (H.map (QuotientGroup.mk' N)).FiniteIndex :=
    FiniteIndex.map_of_surjective H (QuotientGroup.mk'_surjective N)
  let q := QuotientGroup.mk' N
  let e := QuotientGroup.quotientEquivQuotientMapOfLE hNH
  let := Fintype.ofFinite (G ⧸ H)
  let := Fintype.ofFinite ((G ⧸ N) ⧸ H.map q)
  have hmem (x : G) : q x ∈ H.map q ↔ x ∈ H := by
    rw [← Subgroup.mem_comap, QuotientGroup.comap_map_mk', sup_eq_right.mpr hNH]
  funext g
  -- Restate pointwise with `QuotientGroup.mk' N` folded into its local name `q`, which the
  -- conjugation identity `hconj` below is stated in.
  change (H.map q).indClassFun f (q g) = H.indClassFun (f ∘ q.subgroupMap H) g
  rw [Subgroup.indClassFun_apply, Subgroup.indClassFun_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, ← Function.indTerm_apply]
  have ht : (QuotientGroup.mk (q t.out) : (G ⧸ N) ⧸ H.map q) = e t := by
    simpa only [e, q, QuotientGroup.coe_mk', QuotientGroup.quotientEquivQuotientMapOfLE_mk] using
      congrArg e (QuotientGroup.out_eq' t)
  rw [Function.indTerm_eq_of_mk_eq_of_conj f hf _ _ _ ((QuotientGroup.out_eq' _).trans ht.symm)]
  have hconj : (q t.out)⁻¹ * q g * q t.out = q (t.out⁻¹ * g * t.out) := by simp
  simp only [Function.indTerm_apply, hconj]
  by_cases ht' : t.out⁻¹ * g * t.out ∈ H
  · rw [dite_eq_left ((hmem _).mpr ht'), dite_eq_left ht']
    rfl
  · rw [dite_eq_right (fun h => ht' ((hmem _).mp h)), dite_eq_right ht']

/-! ### The group-sum form -/

open scoped Classical in
/-- **The group-sum form of the induced class function**, with no division. For a
conjugation-invariant function `f` on `S`, summing the conjugation summand over all of `G` rather
than over coset representatives adds `|S|` copies of the induced value. No multiplication on the
coefficients is needed. -/
theorem natCard_nsmul_indClassFun (S : Subgroup G) [Fintype G] {f : S → k}
    (hf : ∀ y s, f (s * y * s⁻¹) = f y) (g : G) :
    Nat.card S • indClassFun S f g =
      ∑ x : G, if h : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, h⟩ else 0 := by
  let := Fintype.ofFinite (G ⧸ S)
  let e : G ≃ (G ⧸ S) × S := groupEquivQuotientProdSubgroup
  have hterm (q : G ⧸ S) (s : S) : Function.indTerm f g (e.symm (q, s)) =
      Function.indTerm f g q.out := by
    refine Function.indTerm_eq_of_mk_eq_of_conj f hf _ _ _ ?_
    simpa only [e, groupEquivQuotientProdSubgroup_apply_fst,
      QuotientGroup.out_eq'] using congrArg Prod.fst (e.apply_symm_apply (q, s))
  calc Nat.card S • indClassFun S f g
      = ∑ q : G ⧸ S, ∑ _s : S, Function.indTerm f g q.out := by
        simp [indClassFun, Finset.sum_nsmul]
    _ = ∑ q : G ⧸ S, ∑ s : S, Function.indTerm f g (e.symm (q, s)) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => (hterm q s).symm
    _ = ∑ x : G, Function.indTerm f g x := by
        rw [← e.symm.sum_comp (fun x => Function.indTerm f g x), Fintype.sum_prod_type]
    -- the remaining step only unfolds the summand
    _ = _ := rfl

/-- Inducing the restriction of a conjugation-invariant function to a normal subgroup of finite
index multiplies it by the index on the subgroup and gives zero outside it. -/
theorem indClassFun_comp_subtype_apply_of_normal (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    {f : G → k} (hf : ∀ g c, f (c * g * c⁻¹) = f g) (g : G) :
    open Classical in
    N.indClassFun (fun n : N => f n) g = if g ∈ N then N.index • f g else 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  rw [N.indClassFun_apply]
  have hmem (c : G) : c⁻¹ * g * c ∈ N ↔ g ∈ N := by
    rw [mul_assoc, (inferInstance : N.Normal).mem_comm_iff]
    simp [mul_assoc]
  split_ifs with hg
  · have hterm (c : G) : f (c⁻¹ * g * c) = f g := by simpa using hf g c⁻¹
    simp only [hmem, hg, dite_true, hterm, Finset.sum_const, Finset.card_univ, N.index_eq_card,
      Nat.card_eq_fintype_card]
  · simp [hmem, hg]

end Subgroup

end AddCommMonoid

section Semiring

variable [Semiring k]

/-! ### Conjugation invariance -/

section ClassFun

variable {f : S → k}

namespace Function

/-- For a class function `f` on `S`, the induction summand depends only on the left coset of its
representative. -/
theorem indTerm_eq_of_mk_eq (f : S → k) (hf : f ∈ ClassFunction k S) (g x y : G)
    (hxy : (QuotientGroup.mk x : G ⧸ S) = QuotientGroup.mk y) :
    indTerm f g x = indTerm f g y :=
  indTerm_eq_of_mk_eq_of_conj f (ClassFunction.mem_iff.mp hf) g x y hxy

end Function

namespace Subgroup

/-- Class-function induction can be summed over right cosets by taking inverse representatives. -/
theorem sum_rightCosets_indTerm_eq_indClassFun (S : Subgroup G) [S.FiniteIndex]
    [Fintype (Quotient (QuotientGroup.rightRel S))] {f : S → k}
    (hf : f ∈ ClassFunction k S) (g : G) :
    (∑ q : Quotient (QuotientGroup.rightRel S), Function.indTerm f g q.out⁻¹) =
      S.indClassFun f g := by
  classical
  let := Fintype.ofFinite (G ⧸ S)
  rw [indClassFun_apply]
  apply Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  intro q
  rw [← Function.indTerm_apply]
  exact Function.indTerm_eq_of_mk_eq _ hf _ _ _
    ((QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q).symm.trans
      (Quotient.out_eq' _).symm)

/-- **The induced function of a class function is a class function.** -/
theorem indClassFun_mem_classFunction (S : Subgroup G) [S.FiniteIndex] {f : S → k}
    (hf : f ∈ ClassFunction k S) :
    indClassFun S f ∈ ClassFunction k G :=
  ClassFunction.mem_iff.mpr (indClassFun_conj S (ClassFunction.mem_iff.mp hf))

end Subgroup

end ClassFun

namespace Subgroup

/-! ### The projection formula -/

section Projection

variable {f : G → k}

/-- **The projection formula for the induced class function**:
`Ind_S^G ((Res_S f) · ψ) = f · Ind_S^G ψ` for a class function `f` of `G` and an arbitrary
function `ψ` on `S`.

This is the class-function shadow of the tensor identity `TauCeti.indProjection`, and it is what
makes induction a map of modules over the semiring of class functions: an induced function may be
multiplied by `f` either before or after inducing.  Only `f` is required to be a class function;
the identity is pointwise in `ψ`. -/
@[simp]
theorem indClassFun_comp_subtype_mul (S : Subgroup G) [S.FiniteIndex]
    (hf : f ∈ ClassFunction k G) (ψ : S → k) :
    indClassFun S ((fun s : S => f s) * ψ) = f * indClassFun S ψ := by
  simpa only [smul_eq_mul] using
    indClassFun_comp_subtype_smul S (ClassFunction.mem_iff.mp hf) ψ

end Projection

/-! ### The induced class function as a linear map -/

/-- **Induction of class functions**, packaged as a `k`-linear map
`ClassFunction k S →ₗ[k] ClassFunction k G`. -/
noncomputable def indClassFunction (S : Subgroup G) [S.FiniteIndex] :
    ClassFunction k S →ₗ[k] ClassFunction k G where
  toFun f := ⟨indClassFun S f.val, indClassFun_mem_classFunction S f.property⟩
  map_add' f₁ f₂ := Subtype.ext (indClassFun_add S f₁.val f₂.val)
  map_smul' c f := Subtype.ext (indClassFun_smul S c f.val)

@[simp]
theorem indClassFunction_apply (S : Subgroup G) [S.FiniteIndex]
    (f : ClassFunction k S) (g : G) :
    (indClassFunction S f).val g = indClassFun S f.val g :=
  (rfl)

end Subgroup

end Semiring

/-! ### Averaging -/

namespace Subgroup

section DivisionSemiring

variable [DivisionSemiring k]

open scoped Classical in
/-- **The averaged group-sum form of induction for a class function `f` on `S`.**
The order of the subgroup must be invertible in the coefficient division semiring; without that
hypothesis, `Subgroup.natCard_nsmul_indClassFun` is the division-free identity to use. -/
theorem indClassFun_eq_natCard_inv_mul_sum (S : Subgroup G) [Fintype G] {f : S → k}
    (hS : IsUnit (Nat.card S : k)) (hf : f ∈ ClassFunction k S) (g : G) :
    indClassFun S f g =
      (Nat.card S : k)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, h⟩ else 0 := by
  rw [← natCard_nsmul_indClassFun S (ClassFunction.mem_iff.mp hf) g, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hS.ne_zero, one_mul]

end DivisionSemiring

end Subgroup
