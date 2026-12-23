/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Formal implicit functions

* `MvPowerSeries.existsUnique_fixedPoint_of_order_sub` gives a fixed point for a map of
  zero-constant tuples that raises the order of differences by one.
* `MvPowerSeries.existsUnique_subst_eq_of_two_le_order_sub_X` solves a substitution equation
  when the coordinate series agree with the variables through degree one.
* `MvPowerSeries.subst_eq_X_of_subst_eq_X` shows that an inverse of such a tuple is two-sided.
* `MvPowerSeries.existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X` constructs
  the inverse tuple of a two-block law from its left unit equation.
* `MvPowerSeries.existsUnique_subst_eq_zero`: the formal implicit function theorem: if
  `a(0, 0) = 0` and the coefficient of `y` in `a(x, y)` is a unit, then for every series `x`
  with zero constant coefficient there is exactly one series `f` with zero constant coefficient
  and `a(x, f) = 0`.
* `PowerSeries.existsUnique_subst_eq_zero`: its one-variable case `a(X, f) = 0`.

The fixed point uses `MvPowerSeries.exists_forall_le_order_sub`; the substitution estimate
uses `MvPowerSeries.le_order_subst_sub_subst` and Mathlib's `MvPowerSeries.subst_sub`.
For the degree-by-degree construction of the inverse of a formal group law, see Stix,
*A course on finite flat group schemes and p-divisible groups*, §10.2.2.

The implicit function theorem is the fixed point of `f ↦ f - u⁻¹ a(x, f)`, with `u` the
coefficient of `y` in `a`: in degrees up to `n`, `a(x, f) - a(x, g)` agrees with `u (f - g)` when
`f - g` has order at least `n` (`MvPowerSeries.coeff_subst_sub_subst_of_degree_le`). It is
M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Theorem 2.9, p. 33, there
over a field; the statement over a commutative ring follows B. Braams, `lean-COMB`, file
`COMB/FormalSeries/ImplicitFunction.lean` (<https://github.com/bjbraams/lean-COMB>).
-/

public section

namespace MvPowerSeries

variable {ι σ τ R : Type*}

section Ring

variable [Ring R]

/-- A self-map of zero-constant tuples of power series has a unique fixed point if it
improves every common lower bound on the orders of coordinate differences by one. -/
theorem existsUnique_fixedPoint_of_order_sub
    (F : {a : ι → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0} →
      {a : ι → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0})
    (hF : ∀ {a b} {n : ℕ}, (∀ i, (n : ℕ∞) ≤ (a.val i - b.val i).order) →
      ∀ i, ((n + 1 : ℕ) : ℕ∞) ≤ ((F a).val i - (F b).val i).order) :
    ∃! a, F a = a := by
  let u : ℕ → {a : ι → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0} :=
    fun n ↦ F^[n] ⟨0, fun _ ↦ map_zero constantCoeff⟩
  have hsucc (n : ℕ) : u (n + 1) = F (u n) := Function.iterate_succ_apply' F n _
  have hstep (n : ℕ) : ∀ i, (n : ℕ∞) ≤ ((u (n + 1)).val i - (u n).val i).order := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [hsucc] using hF ih
  choose a ha using fun i ↦
    exists_forall_le_order_sub (f := fun n ↦ (u n).val i) (fun n ↦ hstep n i)
  have ha₀ (i : ι) : constantCoeff (a i) = 0 := by
    have h := one_le_order_iff_constCoeff_eq_zero.mp (ha i 1)
    simpa only [map_sub, (u 1).prop i, sub_zero] using h
  let x : {a : ι → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0} := ⟨a, ha₀⟩
  have hsep {b c : {a : ι → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0}}
      (h : ∀ (n : ℕ) i, (n : ℕ∞) ≤ (b.val i - c.val i).order) : b = c := by
    apply Subtype.ext
    funext i
    apply sub_eq_zero.mp
    apply order_eq_top_iff.mp
    exact top_le_iff.mp (ENat.forall_natCast_le_iff_le.mp fun n _ ↦ h n i)
  have hx : F x = x := by
    apply hsep
    intro n i
    have h₁ := hF (a := x) (b := u n) (fun j ↦ ha j n) i
    have h₂ := ha i (n + 1)
    rw [hsucc] at h₂
    have he : (F x).val i - x.val i =
        ((F x).val i - (F (u n)).val i) - (x.val i - (F (u n)).val i) := by abel
    rw [he]
    have hn : (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast n.le_succ
    exact le_order_sub (hn.trans h₁) (hn.trans h₂)
  refine ⟨x, hx, fun y hy ↦ hsep ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih => simpa only [hy, hx] using hF (a := y) (b := x) ih

end Ring

section CommRing

variable [CommRing R]

/-- A finite tuple of coordinate series agreeing with the variables in degrees zero and one
has a unique zero-constant solution to each zero-constant substitution equation. This applies
to the formal group inverse construction of Stix §10.2.2. -/
theorem existsUnique_subst_eq_of_two_le_order_sub_X [Finite σ] (f : σ → MvPowerSeries σ R)
    (hf : ∀ i, (2 : ℕ∞) ≤ (f i - X i).order) (q : σ → MvPowerSeries τ R)
    (hq : ∀ i, constantCoeff (q i) = 0) :
    ∃! a : {a : σ → MvPowerSeries τ R // ∀ i, constantCoeff (a i) = 0},
      ∀ i, substAlgHom (hasSubst_of_constantCoeff_zero a.prop) (f i) = q i := by
  let F (a : {a : σ → MvPowerSeries τ R // ∀ i, constantCoeff (a i) = 0}) :
      {a : σ → MvPowerSeries τ R // ∀ i, constantCoeff (a i) = 0} :=
    ⟨fun i ↦ q i - (f i - X i).subst a.val, fun i ↦ by
      have hzero := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero a.prop) a.prop
        (constantCoeff_eq_zero_of_le_order (by decide) (hf i))
      rw [map_sub, hq i, hzero, sub_zero]⟩
  have hcontract {a b : {a : σ → MvPowerSeries τ R // ∀ i, constantCoeff (a i) = 0}}
      {n : ℕ} (h : ∀ i, (n : ℕ∞) ≤ (a.val i - b.val i).order) (i : σ) :
      ((n + 1 : ℕ) : ℕ∞) ≤ ((F a).val i - (F b).val i).order := by
    have ha := hasSubst_of_constantCoeff_zero a.prop
    have hb := hasSubst_of_constantCoeff_zero b.prop
    have he : (F a).val i - (F b).val i =
        -((f i - X i).subst a.val - (f i - X i).subst b.val) := by
      dsimp only [F]
      abel
    rw [he, order_neg]
    have hn : n + 2 - 1 = n + 1 := by omega
    simpa only [hn] using le_order_subst_sub_subst (hf i) ha hb a.prop b.prop h
  have hsolve (a : {a : σ → MvPowerSeries τ R // ∀ i, constantCoeff (a i) = 0}) :
      F a = a ↔ ∀ i, substAlgHom (hasSubst_of_constantCoeff_zero a.prop) (f i) = q i := by
    rw [Subtype.ext_iff, funext_iff]
    apply forall_congr'
    intro i
    have ha := hasSubst_of_constantCoeff_zero a.prop
    have he : (F a).val i = a.val i + (q i - (f i).subst a.val) := by
      dsimp only [F]
      rw [subst_sub ha, subst_X ha]
      abel
    rw [he, add_eq_left, sub_eq_zero, substAlgHom_apply, eq_comm]
  obtain ⟨a, ha, huniq⟩ := existsUnique_fixedPoint_of_order_sub F (fun h i ↦ hcontract h i)
  exact ⟨a, (hsolve a).mp ha, fun b hb ↦ huniq b ((hsolve b).mpr hb)⟩

/-- A zero-constant right substitution inverse of a finite tuple with identity linear part
and zero constant coefficients is also a left substitution inverse. -/
theorem subst_eq_X_of_subst_eq_X [Finite σ] (f : σ → MvPowerSeries σ R)
    (hf : ∀ i, (2 : ℕ∞) ≤ (f i - X i).order) {g : σ → MvPowerSeries σ R}
    (hg₀ : ∀ i, constantCoeff (g i) = 0) (hg : ∀ i, subst g (f i) = X i) (i : σ) :
    subst f (g i) = X i := by
  have hf₀ (j : σ) : constantCoeff (f j) = 0 := by
    simpa using constantCoeff_eq_zero_of_le_order (by decide) (hf j)
  have hs := hasSubst_of_constantCoeff_zero hf₀
  let gf : {a : σ → MvPowerSeries σ R // ∀ j, constantCoeff (a j) = 0} :=
    ⟨fun j ↦ subst f (g j), fun j ↦ constantCoeff_subst_eq_zero hs hf₀ (hg₀ j)⟩
  have heq : gf = ⟨X, constantCoeff_X⟩ :=
    (existsUnique_subst_eq_of_two_le_order_sub_X f hf f hf₀).unique
      (by
        intro j
        rw [substAlgHom_apply]
        dsimp only [gf]
        rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg₀) hs, hg j, subst_X hs])
      (fun j ↦ by
        rw [substAlgHom_apply]
        exact congrFun subst_self (f j))
  exact congrArg (fun a ↦ a.val i) heq

/-- Subtracting the restriction to the parameter block and the corresponding variable from
the unknown block leaves a series of order at least two when the restriction to the unknown
block is that variable. -/
theorem two_le_order_sub_rename_killCompl_add_X_of_killCompl_eq_X
    (f : MvPowerSeries (σ ⊕ τ) R) {i : τ}
    (h : killCompl Function.Embedding.inr f = X i) :
    2 ≤ (f - (rename Function.Embedding.inl (killCompl Function.Embedding.inl f) +
      X (Sum.inr i))).order := by
  let e : σ ↪ σ ⊕ τ := Function.Embedding.inl
  let e' : τ ↪ σ ⊕ τ := Function.Embedding.inr
  have hc : constantCoeff (killCompl e f) = 0 := by
    rw [constantCoeff_killCompl, ← constantCoeff_killCompl e' f, h, constantCoeff_X]
  have hcross : killCompl e' (rename e (killCompl e f)) = 0 := by
    rw [killCompl_rename_of_disjoint (fun _ _ ↦ Sum.inl_ne_inr), hc, map_zero]
  apply two_le_order_of_killCompl_sum_eq_zero
  · have h₀ := killCompl_X_eq_zero (R := R) (e := e) (t := (Sum.inr i : σ ⊕ τ)) (by simp [e])
    rw [map_sub, map_add, killCompl_rename_app, h₀, add_zero, sub_self]
  · have hX := killCompl_X (R := R) (e := Function.Embedding.inr) (σ := τ) (τ := σ ⊕ τ) i
    simp only [Function.Embedding.inr_apply] at hX
    rw [map_sub, map_add, h, hX, hcross]
    simp only [zero_add, sub_self]

/-- A tuple of series with `F(0, Y) = Y` admits a unique zero-constant tuple `a` solving
`F(X, a(X)) = 0` for finite parameter and unknown blocks. Taking the same index type for both
blocks gives the inverse series of a formal group law (Stix §10.2.2). -/
theorem existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X [Finite σ] [Finite τ]
    (f : τ → MvPowerSeries (σ ⊕ τ) R)
    (h : ∀ i, killCompl Function.Embedding.inr (f i) = X i) :
    ∃! a : {a : τ → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0},
      ∀ i, substAlgHom (HasSubst.X.sumElim (hasSubst_of_constantCoeff_zero a.prop)) (f i) = 0 := by
  let l (i : τ) : MvPowerSeries σ R := killCompl Function.Embedding.inl (f i)
  let g : σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R :=
    Sum.elim (X ∘ Sum.inl) (fun i ↦ f i - rename Function.Embedding.inl (l i))
  have hg : ∀ i, 2 ≤ (g i - X i).order := by
    rintro (i | i)
    · simp only [g, Sum.elim_inl, Function.comp_apply, sub_self, order_zero, le_top]
    · simpa only [g, l, Sum.elim_inr, sub_sub] using
        two_le_order_sub_rename_killCompl_add_X_of_killCompl_eq_X (f i) (h i)
  let q : σ ⊕ τ → MvPowerSeries σ R := Sum.elim X (-l)
  have hq : ∀ i, constantCoeff (q i) = 0 := by
    rintro (i | i)
    · exact constantCoeff_X i
    · simpa only [q, l, Sum.elim_inr, Pi.neg_apply, map_neg, neg_eq_zero, constantCoeff_killCompl,
        constantCoeff_X] using congrArg constantCoeff (h i)
  have hrename {z : σ ⊕ τ → MvPowerSeries σ R} (hz : HasSubst z)
      (hleft : ∀ i, z (Sum.inl i) = X i) (p : MvPowerSeries σ R) :
      (rename (Function.Embedding.inl : σ ↪ σ ⊕ τ) p).subst z = p := by
    have he : z ∘ (Function.Embedding.inl : σ ↪ σ ⊕ τ) = X := funext hleft
    rw [subst_rename _ _ hz, he, subst_self, id_eq]
  obtain ⟨b, hb, huniq⟩ := existsUnique_subst_eq_of_two_le_order_sub_X g hg q hq
  have hleft (i : σ) : b.val (Sum.inl i) = X i := by
    simpa only [g, q, Sum.elim_inl, Function.comp_apply, substAlgHom_X] using hb (Sum.inl i)
  let a : {a : τ → MvPowerSeries σ R // ∀ i, constantCoeff (a i) = 0} :=
    ⟨b.val ∘ Sum.inr, fun i ↦ b.prop (Sum.inr i)⟩
  have hab : Sum.elim X a.val = b.val :=
    funext fun | .inl i => (hleft i).symm | .inr _ => rfl
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hi := hb (Sum.inr i)
    simp only [g, q, Sum.elim_inr, Pi.neg_apply, map_sub, substAlgHom_apply,
      hrename (hasSubst_of_constantCoeff_zero b.prop) hleft] at hi
    rw [substAlgHom_apply, hab]
    exact sub_eq_neg_self.mp hi
  · intro c hc
    let c' : {d : σ ⊕ τ → MvPowerSeries σ R // ∀ i, constantCoeff (d i) = 0} :=
      ⟨Sum.elim X c.val, fun | .inl i => constantCoeff_X i | .inr i => c.prop i⟩
    have hc' : c' = b := huniq c' <| by
      intro i
      have hs := hasSubst_of_constantCoeff_zero c'.prop
      cases i with
      | inl i => exact substAlgHom_X hs (Sum.inl i)
      | inr i =>
        simp only [g, q, Sum.elim_inr, Pi.neg_apply, map_sub, substAlgHom_apply,
          hrename hs (fun _ ↦ rfl)]
        have hi : (f i).subst (Sum.elim X c.val) = 0 := by simpa only [substAlgHom_apply] using hc i
        exact (congrArg (fun z ↦ z - l i) hi).trans (zero_sub _)
    exact Subtype.ext (funext fun i ↦ congrArg (fun d ↦ d.val (Sum.inr i)) hc')

/-- **The formal implicit function theorem.** Let `a(x, y)` be a power series in two variables
over a commutative ring with `a(0, 0) = 0` and with `∂a/∂y (0, 0)`, the coefficient of `y`, a
unit. For every series `x` with zero constant coefficient there is exactly one series `f` with
zero constant coefficient and `a(x, f) = 0`. -/
theorem existsUnique_subst_eq_zero {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0)
    (ha₁ : IsUnit (coeff (Finsupp.single 1 1) a)) {x : MvPowerSeries τ R}
    (hx : constantCoeff x = 0) :
    ∃! f : MvPowerSeries τ R, constantCoeff f = 0 ∧ a.subst ![x, f] = 0 := by
  have hpair {f : MvPowerSeries τ R} (hf : constantCoeff f = 0) :
      ∀ i, constantCoeff ((![x, f] : Fin 2 → MvPowerSeries τ R) i) = 0 :=
    Fin.forall_fin_two.mpr ⟨hx, hf⟩
  let v : R := ↑ha₁.unit⁻¹
  -- The equation `a(x, f) = 0` is the fixed-point equation `f = f - v a(x, f)`.
  let F (f : {f : Unit → MvPowerSeries τ R // ∀ i, constantCoeff (f i) = 0}) :
      {f : Unit → MvPowerSeries τ R // ∀ i, constantCoeff (f i) = 0} :=
    ⟨fun _ ↦ f.val () - C v * a.subst ![x, f.val ()], fun _ ↦ by
      rw [map_sub, map_mul, f.prop, constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero (hpair (f.prop ()))) (hpair (f.prop ())) ha,
        mul_zero, sub_zero]⟩
  have hcontract {f g : {f : Unit → MvPowerSeries τ R // ∀ i, constantCoeff (f i) = 0}}
      {n : ℕ} (h : ∀ i, (n : ℕ∞) ≤ (f.val i - g.val i).order) (i : Unit) :
      ((n + 1 : ℕ) : ℕ∞) ≤ ((F f).val i - (F g).val i).order := by
    refine nat_le_order fun e he ↦ ?_
    have hfg : ∀ j, (n : ℕ∞) ≤ ((![x, f.val ()] : Fin 2 → MvPowerSeries τ R) j -
        (![x, g.val ()] : Fin 2 → MvPowerSeries τ R) j).order :=
      Fin.forall_fin_two.mpr ⟨by simp, h ()⟩
    have hd := coeff_subst_sub_subst_of_degree_le a (hpair (f.prop ())) (hpair (g.prop ())) hfg
      (Nat.lt_succ_iff.mp he)
    have he' : (F f).val i - (F g).val i = (f.val () - g.val ()) -
        C v * (a.subst ![x, f.val ()] - a.subst ![x, g.val ()]) := by
      dsimp only [F]
      ring
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, map_zero,
      smul_eq_mul, mul_zero, zero_add] at hd
    rw [he', map_sub, coeff_C_mul, hd, ← mul_assoc, ← ha₁.unit_spec, Units.inv_mul, one_mul,
      sub_self]
  have hsolve (f : {f : Unit → MvPowerSeries τ R // ∀ i, constantCoeff (f i) = 0}) :
      F f = f ↔ a.subst ![x, f.val ()] = 0 := by
    rw [Subtype.ext_iff, funext_iff, Unique.forall_iff]
    dsimp only [F]
    rw [sub_eq_self, ((Units.isUnit _).map C).mul_right_eq_zero]
  obtain ⟨f, hf, huniq⟩ := existsUnique_fixedPoint_of_order_sub F (fun h i ↦ hcontract h i)
  refine ⟨f.val (), ⟨f.prop (), (hsolve f).mp hf⟩, fun g ⟨hg₀, hg⟩ ↦ ?_⟩
  let g' : {f : Unit → MvPowerSeries τ R // ∀ i, constantCoeff (f i) = 0} :=
    ⟨fun _ ↦ g, fun _ ↦ hg₀⟩
  exact congrArg (fun f ↦ f.val ()) (huniq g' ((hsolve g').mpr hg))

end CommRing

end MvPowerSeries

namespace PowerSeries

open scoped PowerSeries

variable {R : Type*} [CommRing R]

/-- **The formal implicit function theorem** in one variable: if `a(x, y)` is a power series in
two variables over a commutative ring with `a(0, 0) = 0` and with `∂a/∂y (0, 0)`, the coefficient
of `y`, a unit, then there is exactly one power series `f` with `f(0) = 0` and `a(X, f) = 0`. -/
theorem existsUnique_subst_eq_zero {a : MvPowerSeries (Fin 2) R}
    (ha : MvPowerSeries.constantCoeff a = 0)
    (ha₁ : IsUnit (MvPowerSeries.coeff (Finsupp.single 1 1) a)) :
    ∃! f : R⟦X⟧, constantCoeff f = 0 ∧ a.subst ![(X : R⟦X⟧), f] = 0 := by
  have hX : MvPowerSeries.constantCoeff (X : R⟦X⟧) = 0 := by
    rw [← constantCoeff_eq, constantCoeff_X]
  simpa only [← constantCoeff_eq] using MvPowerSeries.existsUnique_subst_eq_zero ha ha₁ hX

end PowerSeries
