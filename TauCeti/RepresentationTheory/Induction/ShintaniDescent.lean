/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.GroupTheory.DoubleCoset.Finite

/-!
# Shintani descent commutes with induction

Let a finite group `Q` act on a finite group `N` through `φ : Q →* MulAut N`, let `σ : Q`, and let
`ρ` be a twisted root function for `σ` (`MonoidHom.IsTwistedRoot`), so that the roots
`inl (ρ γ) * inr σ` of the points `γ` fixed by `φ σ` parametrize the coset of `σ` in `N ⋊[φ] Q` up
to conjugation by `N`. A function on `N ⋊[φ] Q` descends to a function on the fixed points `N^σ`
when its value at every `g` over `σ` is the value at `γ` with `g ^ orderOf σ = inl γ`
(`MonoidHom.DescendsOnCoset`).

Let `B` be a subgroup of `N` stable under the action of `Q` that contains the root `ρ γ` of each of
its fixed points `γ`, and let `P = B ⋊ Q`, the subgroup of the elements `g` with `g.left ∈ B`. This
file proves that descent commutes with induction: if a class function `Ψ` on `P` descends over the
coset of `σ` to `X` on the fixed points `B^σ = B ∩ N^σ`, then the class function induced from `Ψ`
on `N ⋊[φ] Q` descends to the class function induced from `X` on `N^σ`.

In Shintani descent `N = GL_n(k')`, `Q = Gal(k'/k)` for finite fields `k ⊆ k'`, `N^σ = GL_n(k₀)`
for the fixed field `k₀` of `σ`, and `B` is a group of block upper triangular matrices, whose
roots are block upper triangular as they are polynomials in the matrix; the theorem says that
parabolic induction commutes with descent.

## Main results

* `MonoidHom.IsTwistedRoot.descendsOnCoset_indClassFun`: induction from `P` to `N ⋊[φ] Q` and
  from `B^σ` to `N^σ` commutes with descent over the coset of `σ`.

## Implementation notes

Both induced functions are evaluated through the group-sum form
`Subgroup.natCard_nsmul_indClassFun`. Since `P` contains `Q`, the sum over `N ⋊[φ] Q` defining
the induction of `Ψ` at a root `r` is `#Q` times the sum over the conjugates of `r` by `N`. The
conjugates lying in `P` come from the products `v * b` with `v` fixed by `φ σ` and `b ∈ B`
(`MonoidHom.IsTwistedRoot.exists_mul_mul_inv_eq_of_mem` applied to `B`), and these products cover
each element `#(B ∩ N^σ)` times (`Subgroup.sum_sum_mul_eq_natCard_inf_nsmul_sum`). The resulting
identity holds after multiplying by group orders, so multiplication by a nonzero natural number
is assumed injective on the coefficients (`HasUniqueDiv`).

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The statement and the route of the proof follow `New.DescendsOnCoset.induce`,
  `New.IsRootChoice.descendsOnCoset_comp` and `New.DescendsTo.induceClassFn_parabolic`
  in `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` and
  `src/Lib/LocalGL/Shintani/CosetDescent.lean` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset SemidirectProduct
open scoped Pointwise

namespace TauCeti

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : fixedSubgroup (φ σ).toMonoidHom → N} {k : Type*} [AddCommMonoid k]
  {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)} {Ψ : P → k}
  {X : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom) → k}

/-- The root of a fixed point `δ` lies in `P` exactly when `δ ∈ B`. -/
private theorem inl_mul_inr_mem_iff (h : φ.IsTwistedRoot σ ρ) (hB : ∀ b ∈ B, φ σ b ∈ B)
    (hρ : ∀ γ : fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (δ : fixedSubgroup (φ σ).toMonoidHom) :
    inl (ρ δ) * inr σ ∈ P ↔ (δ : N) ∈ B := by
  simp only [hP, mul_left, left_inl, left_inr, map_one, mul_one]
  refine ⟨fun hδ ↦ ?_, hρ δ⟩
  rw [← h.twistedNorm_eq δ]
  exact (φ σ).toMonoidHom.twistedNorm_mem hB hδ _

/-- At a point `v` fixed by `φ σ`, the summand of the induction of `Ψ` at the root of `γ` is the
summand of the induction of `X` at `γ`. -/
private theorem indTerm_inl_mul_inr (h : φ.IsTwistedRoot σ ρ) (hB : ∀ b ∈ B, φ σ b ∈ B)
    (hρ : ∀ γ : fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B)
    (hX : ∀ (g : P) (γ : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ = inl ((γ : fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ)
    (γ v : fixedSubgroup (φ σ).toMonoidHom) :
    Function.indTerm Ψ (inl (ρ γ) * inr σ) (inl (v : N)) = Function.indTerm X γ v := by
  classical
  -- conjugation by `inl v⁻¹` carries the root of `γ` to the root of `v⁻¹ * γ * v`
  have hconj : (inl (v : N))⁻¹ * (inl (ρ γ) * inr σ) * inl (v : N) =
      (inl (ρ (v⁻¹ * γ * v)) * inr σ : N ⋊[φ] Q) := by
    rw [← map_inv, ← inv_inv (inl (v : N)), ← map_inv]
    exact h.inl_mul_mul_inv (v⁻¹ : fixedSubgroup (φ σ).toMonoidHom).property
      (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv])
  rw [Function.indTerm_apply, Function.indTerm_apply]
  simp only [hconj, inl_mul_inr_mem_iff h hB hρ hP, Subgroup.mem_subgroupOf]
  split_ifs with hδ
  · exact hX _ ⟨_, Subgroup.mem_subgroupOf.mpr hδ⟩ (by simp) (h.inl_mul_inr_pow_orderOf _)
  · rfl

/-- If the summand of the induction of `Ψ` at the root of `γ` attached to `inl n` is nonzero,
then `n` is the product of a point fixed by `φ σ` and an element of `B`. -/
private theorem mem_mul_of_indTerm_ne_zero [Finite N] (h : φ.IsTwistedRoot σ ρ)
    (hB : ∀ b ∈ B, φ σ b ∈ B)
    (hρ : ∀ γ : fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (γ : fixedSubgroup (φ σ).toMonoidHom) {n : N}
    (hn : Function.indTerm Ψ (inl (ρ γ) * inr σ) (inl n) ≠ 0) :
    n ∈ (fixedSubgroup (φ σ).toMonoidHom : Set N) * (B : Set N) := by
  classical
  set t : N ⋊[φ] Q := (inl n)⁻¹ * (inl (ρ γ) * inr σ) * inl n
  have ht : t ∈ P := by
    by_contra hc
    exact hn (by simp [Function.indTerm_apply, t, hc])
  have htσ : t.right = σ := by simp [t]
  -- `t` is conjugate by an element `y` of `B` to the root of a fixed point `δ`
  obtain ⟨y, hy, δ, -, hyδ⟩ := h.exists_mul_mul_inv_eq_of_mem hB hρ ((hP t).mp ht)
  have hy' : inl y * (inl (ρ δ) * inr σ) * (inl y)⁻¹ = t :=
    inl_mul_inl_mul_inr_mul_inv_eq_of_eq htσ hyδ
  -- so `inl (n * y)` conjugates the root of `δ` to the root of `γ`, and `n * y` is fixed
  have hconj : inl (n * y) * (inl (ρ δ) * inr σ) * (inl (n * y))⁻¹ =
      (inl (ρ γ) * inr σ : N ⋊[φ] Q) := by
    calc inl (n * y) * (inl (ρ δ) * inr σ) * (inl (n * y))⁻¹
        = inl n * (inl y * (inl (ρ δ) * inr σ) * (inl y)⁻¹) * (inl n)⁻¹ := by
          rw [map_mul]
          group
      _ = inl (ρ γ) * inr σ := by
          rw [hy']
          simp only [t]
          group
  obtain ⟨hfix, -⟩ := h.map_eq_self_and_mul_mul_inv_eq hconj
  exact ⟨n * y, mem_fixedSubgroup.mpr hfix, y⁻¹, B.inv_mem hy, mul_inv_cancel_right n y⟩

/-- As `P` contains `inr q` for every `q : Q`, the sum over `N ⋊[φ] Q` of the summands of the
induction of `Ψ` is `#Q` times their sum over the elements `inl n`. -/
private theorem sum_indTerm_eq [Fintype N] [Fintype Q] (hP : ∀ g, g ∈ P ↔ g.left ∈ B)
    (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y) (g : N ⋊[φ] Q) :
    ∑ x : N ⋊[φ] Q, Function.indTerm Ψ g x =
      Fintype.card Q • ∑ n : N, Function.indTerm Ψ g (inl n) := by
  have hterm (n : N) (q : Q) :
      Function.indTerm Ψ g (equivProd.symm (n, q)) = Function.indTerm Ψ g (inl n) := by
    have hq : (inr q : N ⋊[φ] Q) ∈ P := by simp [hP]
    have hnq : equivProd.symm (n, q) = (inl n * inr q : N ⋊[φ] Q) := by ext <;> simp
    rw [hnq]
    exact Function.indTerm_eq_of_mk_eq_of_conj Ψ hΨ g _ _ (QuotientGroup.mk_mul_of_mem _ hq)
  rw [← equivProd.symm.sum_comp, Fintype.sum_prod_type, ← sum_nsmul]
  exact sum_congr rfl fun n _ ↦ by simp [hterm]

omit [AddCommMonoid k] in
/-- A function `X` to which a class function `Ψ` on `P` descends is a class function on
`B ∩ N^σ`: its value at `δ` is the value of `Ψ` at the root of `δ`. -/
private theorem apply_conj_eq (h : φ.IsTwistedRoot σ ρ)
    (hρ : ∀ γ : fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    (hX : ∀ (g : P) (γ : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ = inl ((γ : fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ)
    (y c : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)) : X (c * y * c⁻¹) = X y := by
  have hroot (δ : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)) : inl (ρ δ) * inr σ ∈ P :=
    (hP _).mpr (by simpa using hρ δ (Subgroup.mem_subgroupOf.mp δ.property))
  have hXroot (δ : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)) : X δ = Ψ ⟨_, hroot δ⟩ :=
    (hX ⟨_, hroot δ⟩ δ (by simp) (h.inl_mul_inr_pow_orderOf δ)).symm
  have hc : inl ((c : fixedSubgroup (φ σ).toMonoidHom) : N) ∈ P :=
    (hP _).mpr (by simpa using Subgroup.mem_subgroupOf.mp c.property)
  -- conjugation by the fixed point `c` carries the root of `y` to the root of `c * y * c⁻¹`
  have hconj : (⟨_, hroot (c * y * c⁻¹)⟩ : P) = ⟨_, hc⟩ * ⟨_, hroot y⟩ * ⟨_, hc⟩⁻¹ :=
    Subtype.ext (h.inl_mul_mul_inv (c : fixedSubgroup (φ σ).toMonoidHom).property
      (by simp only [Subgroup.coe_mul, Subgroup.coe_inv])).symm
  rw [hXroot, hXroot, hconj, hΨ]

/-- The sum over `n : N` of the summands of the induction of `Ψ` at the root of `γ` attached to
`inl n`, multiplied by `#(B ∩ N^σ)`, is `#B` times the sum over `N^σ` of the summands of the
induction of `X` at `γ`: the nonzero summands come from the products `v * b` with `v ∈ N^σ` and
`b ∈ B`, which cover each element `#(B ∩ N^σ)` times. -/
private theorem natCard_nsmul_sum_indTerm_inl [Fintype N]
    [Fintype (fixedSubgroup (φ σ).toMonoidHom)] (h : φ.IsTwistedRoot σ ρ)
    (hρ : ∀ γ : fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    (hX : ∀ (g : P) (γ : B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ = inl ((γ : fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ)
    (γ : fixedSubgroup (φ σ).toMonoidHom) :
    Nat.card (B.subgroupOf (fixedSubgroup (φ σ).toMonoidHom)) •
      ∑ n : N, Function.indTerm Ψ (inl (ρ γ) * inr σ) (inl n) =
        Nat.card B • ∑ v, Function.indTerm X γ v := by
  classical
  have hB (b : N) (hb : b ∈ B) : φ σ b ∈ B := map_mem_of_forall_mem_iff hP σ hb
  rw [← Subgroup.card_map_of_injective (fixedSubgroup _).subtype_injective,
    Subgroup.subgroupOf_map_subtype, inf_comm,
    ← Subgroup.sum_sum_mul_eq_natCard_inf_nsmul_sum _ _ _
      fun n hn ↦ mem_mul_of_indTerm_ne_zero h hB hρ hP γ hn]
  rw [← sum_nsmul]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← indTerm_inl_mul_inr h hB hρ hP hX γ v, Nat.card_eq_fintype_card, ← card_univ,
    ← sum_const]
  refine sum_congr rfl fun b _ ↦ ?_
  have hb : (inl (b : N) : N ⋊[φ] Q) ∈ P := (hP _).mpr b.property
  rw [map_mul]
  exact Function.indTerm_eq_of_mk_eq_of_conj Ψ hΨ _ _ _ (QuotientGroup.mk_mul_of_mem _ hb)

end TauCeti

namespace MonoidHom.IsTwistedRoot

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N} {k : Type*} [AddCommMonoid k]
  {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)} {Ψ : P → k}
  {X : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → k}

/-- **Shintani descent commutes with induction.** Let `N` and `Q` be finite, `ρ` a twisted root
function for `σ`, `B` a subgroup of `N` that contains `ρ γ` for every fixed point `γ ∈ B`, and `P`
a subgroup of `N ⋊[φ] Q` whose elements are the `g` with `g.left ∈ B` (so `P = B ⋊ Q`). Let `Ψ` be
a class function on `P` that descends over the coset of `σ` to `X` on `B ∩ N^σ`: `Ψ g = X γ`
whenever `g` lies over `σ` and `g ^ orderOf σ = inl γ`. Then the class function induced from `Ψ`
on `N ⋊[φ] Q` descends over the coset of `σ` to the class function induced from `X` on `N^σ`.
The coefficients only need cancellation of multiplication by nonzero natural numbers. -/
theorem descendsOnCoset_indClassFun [Finite N] [Finite Q] [HasUniqueDiv k]
    (h : φ.IsTwistedRoot σ ρ)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    (hX : ∀ (g : P) (γ : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ =
          SemidirectProduct.inl ((γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ) :
    φ.DescendsOnCoset σ (P.indClassFun Ψ)
      ((B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun X) := by
  classical
  have := Fintype.ofFinite N
  have := Fintype.ofFinite Q
  rw [h.descendsOnCoset_iff fun x g ↦ Subgroup.indClassFun_conj P hΨ g (SemidirectProduct.inl x)]
  intro γ
  set r : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  -- the induction of `Ψ` at `r`, through the sum over the conjugates of `r` by `N`
  have h₁ : Nat.card P • P.indClassFun Ψ r =
      Fintype.card Q • ∑ n : N, Function.indTerm Ψ r (SemidirectProduct.inl n) := by
    rw [Subgroup.natCard_nsmul_indClassFun P hΨ, ← TauCeti.sum_indTerm_eq hP hΨ r]
    simp only [Function.indTerm_apply]
  -- the conjugates in `P` come from `N^σ * B`, covered `#(B ∩ N^σ)` times
  have h₂ := TauCeti.natCard_nsmul_sum_indTerm_inl h hρ hP hΨ hX γ
  -- the induction of `X` at `γ`
  have h₃ : Nat.card (B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)) •
      (B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun X γ =
        ∑ v, Function.indTerm X γ v := by
    rw [Subgroup.natCard_nsmul_indClassFun _ (TauCeti.apply_conj_eq h hρ hP hΨ hX) γ]
    simp only [Function.indTerm_apply]
  -- multiply by `#(B ∩ N^σ) * #P`, where `#P = #B * #Q`, and compare
  have hs : Nat.card (B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)) ≠ 0 :=
    Nat.card_pos.ne'
  rw [natCard_eq_natCard_mul_natCard_of_forall_mem_iff hP, Nat.card_eq_fintype_card (α := Q)] at h₁
  generalize Nat.card (B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)) = s at hs h₂ h₃
  exact nsmul_right_injective
    (Nat.mul_ne_zero hs (Nat.mul_ne_zero Nat.card_pos.ne' Fintype.card_ne_zero) :
      s * (Nat.card B * Fintype.card Q) ≠ 0) <|
  calc (s * (Nat.card B * Fintype.card Q)) • P.indClassFun Ψ r
      = s • Fintype.card Q • ∑ n : N, Function.indTerm Ψ r (SemidirectProduct.inl n) := by
        rw [mul_nsmul', h₁]
    _ = Fintype.card Q • Nat.card B • ∑ v, Function.indTerm X γ v := by
        rw [smul_comm, h₂]
    _ = (s * (Nat.card B * Fintype.card Q)) •
          (B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun X γ := by
        rw [← h₃, smul_smul, smul_smul]
        congr 1
        ring

end MonoidHom.IsTwistedRoot
