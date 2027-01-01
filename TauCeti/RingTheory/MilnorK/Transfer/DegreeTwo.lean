/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The norm on `K₂` is determined by the projection formula

Let `F` be a field and let `T_E : K₂(E) → A` be a family of homomorphisms to a fixed abelian group,
one for each finite extension `E / F`, such that

`T_E {a, b} = T_K {a, N_{E/K}(b)}` for `F ⊆ K ⊆ E`, `a ∈ Kˣ` and `b ∈ Eˣ`.

Then `T_E = T_F ∘ N_{E/F}` for every finite extension `E / F`, where `N_{E/F}` is the norm on
`K₂`. So a map out of `K₂` which
is defined over all finite extensions of `F` commutes with the norm on `K₂` as soon as it
satisfies the projection formula on symbols with one entry in a smaller field.

Since the norm on `K₂` satisfies the same formula, it is enough to show that the family is zero
when `T_F = 0`. That is an induction on the degree of `a` over `F`, for the symbol `{a, b}`. The
projection formula reduces to the case `b ∈ F(a)`, so that `b = g(a)` for a polynomial `g` over
`F` whose degree is smaller than that of `a`. For an irreducible factor `q` of `g` over `F(a)`,
with a root `β`, the value `q(a)` is the norm of `a - β`, and the Steinberg relation for
`β / a + (a - β) / a = 1` expresses `{a, a - β}` by symbols whose first entry is `β` or whose
second entry is `-1`. The degree of `β` over `F` is at most that of `g`. This is the
division argument by which Bass and Tate generate the Milnor K-theory of a simple extension.

## Main results

* `TauCeti.MilnorK.degreeTwoEquiv_transfer_degreeTwoEquiv_symm_symbol_algebraMap`: the
  projection formula for the norm on `K₂`, in terms of symbols.
* `TauCeti.SymbolGroup.apply_transfer_of_apply_symbol_algebraMap`: the norm on `K₂` is determined by
  the projection formula.

## References

* H. Bass and J. Tate, *The Milnor ring of a global field*, in Algebraic K-Theory II, Lecture
  Notes in Math. 342, Springer, 1973, §I.5.
-/

public section

open IntermediateField Module Polynomial

universe u v

namespace TauCeti.MilnorK

/-- The norm on `K₂` satisfies the projection formula on symbols with one entry in the smaller
field. -/
@[simp]
theorem degreeTwoEquiv_transfer_degreeTwoEquiv_symm_symbol_algebraMap {K E : Type u}
    [Field K] [Field E] [Algebra K E] (a : Kˣ) (b : Eˣ) :
    degreeTwoEquiv K (transfer K E 2 ((degreeTwoEquiv E).symm
      (SymbolGroup.symbol (Units.map (algebraMap K E : K →* E) a) b))) =
      SymbolGroup.symbol a (Algebra.normUnits K b) := by
  rw [← LinearEquiv.eq_symm_apply]
  refine Subtype.ext ?_
  rw [coe_degreeTwoEquiv_symm_symbol, coe_transfer_map_algebraMap_mul_ofUnit
    (degreeOneEquiv (Additive.ofMul a)) b _ (by simp)]
  simp

end TauCeti.MilnorK

namespace TauCeti.SymbolGroup

variable {F : Type u} [Field F] {A : Type v} [AddCommGroup A]
  {T : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E], SymbolGroup E →+ A}

section Vanishing

variable
  (hT : ∀ (K E : Type u) [Field K] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional F E] (a : Kˣ) (b : Eˣ),
    T E (symbol (Units.map (algebraMap K E : K →* E) a) b) =
      T K (symbol a (Algebra.normUnits K b)))
  (hF : T F = 0)

include hT hF

/-- If `T_F = 0`, then `T_E {a, b} = 0` for `a` in the base field `F`. -/
private theorem apply_symbol_algebraMap_left {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E] (a : Fˣ) (b : Eˣ) :
    T E (symbol (Units.map (algebraMap F E : F →* E) a) b) = 0 := by
  rw [hT F E, hF, zero_apply]

/-- If `T_F = 0`, then `T_E {a, b} = 0` for `b` in the base field `F`. -/
private theorem apply_symbol_algebraMap_right {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E] (a : Eˣ) (b : Fˣ) :
    T E (symbol a (Units.map (algebraMap F E : F →* E) b)) = 0 := by
  rw [symbol_swap, map_neg, apply_symbol_algebraMap_left hT hF, neg_zero]

/-- If `T_F = 0`, then `T_E {a, a} = 0`, because `{a, a} = {a, -1}`. -/
private theorem apply_symbol_self {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E] (a : Eˣ) : T E (symbol a a) = 0 := by
  have h : Units.map (algebraMap F E : F →* E) (-1) = -1 := Units.ext (by simp)
  rw [symbol_self, ← h, apply_symbol_algebraMap_right hT hF]

/-- If `T_F = 0` and `T_E {β, c} = 0` for every `c`, then `T_E {a, a - β} = 0`. -/
private theorem apply_symbol_sub_eq_zero {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E] {a u : Eˣ} {β : E} (hu : (u : E) = a - β)
    (hβ : ∀ b c : Eˣ, (b : E) = β → T E (symbol b c) = 0) : T E (symbol a u) = 0 := by
  by_cases h0 : β = 0
  · obtain rfl : u = a := Units.ext (by rw [hu, h0, sub_zero])
    exact apply_symbol_self hT hF u
  · have hst : symbol (Units.mk0 β h0 * a⁻¹) (u * a⁻¹) = 0 :=
      symbol_eq_zero_of_add_eq_one (by simp [hu, ← add_mul])
    have := congrArg (T E) hst
    simpa [hβ _ _ (Units.val_mk0 h0), apply_symbol_self hT hF a] using this

/-- The induction step for an irreducible factor `q` of `g`: if `T_F = 0` and `T_E {b, c} = 0`
whenever `b` has degree less than `n` over `F`, then `T_K {a, q(a)} = 0` for every irreducible
factor `q` over `K` of a nonzero polynomial `g` over `F` of degree less than `n`. -/
private theorem apply_symbol_eval_irreducible {K : Type u} [Field K] [Algebra F K]
    [FiniteDimensional F K] {n : ℕ}
    (ih : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] (b c : Eˣ),
      (minpoly F (b : E)).natDegree < n → T E (symbol b c) = 0)
    {g : F[X]} (hg0 : g ≠ 0) (hg : g.natDegree < n) (a : Kˣ) {q : K[X]} (hq : q.Monic)
    (hirr : Irreducible q) (hqg : q ∣ g.map (algebraMap F K)) (u : Kˣ)
    (hu : (u : K) = q.eval (a : K)) : T K (symbol a u) = 0 := by
  have : Fact (Irreducible q) := ⟨hirr⟩
  have : FiniteDimensional K (AdjoinRoot q) := hq.finite_adjoinRoot
  have : FiniteDimensional F (AdjoinRoot q) := .trans F K _
  have hnorm : Algebra.norm K (algebraMap K (AdjoinRoot q) a - AdjoinRoot.root q) = u := by
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.norm_algebraMap_sub_root hq, hu]
  have hne : algebraMap K (AdjoinRoot q) a - AdjoinRoot.root q ≠ 0 :=
    Algebra.norm_ne_zero_iff.mp (hnorm ▸ u.ne_zero)
  have hroot : aeval (AdjoinRoot.root q) g = 0 := by
    rw [← aeval_map_algebraMap K, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hqg
  obtain rfl : Algebra.normUnits K (Units.mk0 _ hne) = u := Units.ext (by simpa using hnorm)
  rw [← hT K (AdjoinRoot q)]
  refine apply_symbol_sub_eq_zero hT hF (β := AdjoinRoot.root q) (by simp) fun b c hb ↦ ih _ b c ?_
  rw [hb]
  exact (natDegree_le_of_dvd (minpoly.dvd F _ hroot) hg0).trans_lt hg

/-- The induction step for a monic factor `h` of `g`, by splitting off irreducible factors. -/
private theorem apply_symbol_eval_monic {K : Type u} [Field K] [Algebra F K]
    [FiniteDimensional F K] {n : ℕ}
    (ih : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] (b c : Eˣ),
      (minpoly F (b : E)).natDegree < n → T E (symbol b c) = 0)
    {g : F[X]} (hg0 : g ≠ 0) (hg : g.natDegree < n) (a : Kˣ) {h : K[X]} (hh : h.Monic)
    (hhg : h ∣ g.map (algebraMap F K)) (u : Kˣ) (hu : (u : K) = h.eval (a : K)) :
    T K (symbol a u) = 0 := by
  induction hd : h.natDegree using Nat.strong_induction_on generalizing h u with
  | _ d ihd =>
  by_cases hunit : IsUnit h
  · obtain rfl : u = 1 := Units.ext (by simp [hu, hh.isUnit_iff.mp hunit])
    simp
  · obtain ⟨q, hq, hirr, r, rfl⟩ := exists_monic_irreducible_factor h hunit
    have hr : r.Monic := hq.of_mul_monic_left hh
    rw [eval_mul] at hu
    have hq0 : q.eval (a : K) ≠ 0 := left_ne_zero_of_mul (hu ▸ u.ne_zero)
    have hr0 : r.eval (a : K) ≠ 0 := right_ne_zero_of_mul (hu ▸ u.ne_zero)
    obtain rfl : u = Units.mk0 _ hq0 * Units.mk0 _ hr0 := Units.ext hu
    have hdeg : r.natDegree < d := by
      rw [← hd, hq.natDegree_mul hr]
      have := hirr.natDegree_pos
      lia
    rw [symbol_mul_right, map_add,
      ihd _ hdeg hr ((dvd_mul_left r q).trans hhg) _ (Units.val_mk0 hr0) rfl,
      apply_symbol_eval_irreducible hT hF ih hg0 hg a hq hirr ((dvd_mul_right q r).trans hhg) _
        (Units.val_mk0 hq0),
      add_zero]

/-- A family satisfying the projection formula and vanishing over `F` is zero on symbols. -/
private theorem apply_symbol_eq_zero {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
    (a b : Eˣ) : T E (symbol a b) = 0 := by
  induction hn : (minpoly F (a : E)).natDegree using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  have ha : IsIntegral F (a : E) := .of_finite F _
  -- Replace `E` by the subfield `K` generated by `a`, and `b` by its norm `c`.
  let K := F⟮(a : E)⟯
  have hgen : AdjoinSimple.gen F (a : E) ≠ 0 := fun h ↦
    a.ne_zero (by simpa using congrArg (algebraMap K E) h)
  have hmap : Units.map (algebraMap K E : K →* E) (Units.mk0 _ hgen) = a := Units.ext (by simp)
  rw [← hmap, hT K E]
  generalize Algebra.normUnits K b = c
  -- Write `c = g(a)` with `g` of degree less than that of `a`, and split off the leading
  -- coefficient of `g`.
  obtain ⟨g, hg, hc⟩ := (adjoin.powerBasis ha).exists_eq_aeval (c : K)
  rw [adjoin.powerBasis_dim, hn] at hg
  rw [adjoin.powerBasis_gen, ← eval_map_algebraMap] at hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hc
  have hmonic := monic_mul_leadingCoeff_inv hg0
  have hdvd : g * C g.leadingCoeff⁻¹ ∣ g :=
    (associated_mul_unit_left g _ (isUnit_C.mpr (by simpa using hg0))).dvd
  have hcg : (c : K) = algebraMap F K g.leadingCoeff *
      ((g * C g.leadingCoeff⁻¹).map (algebraMap F K)).eval (AdjoinSimple.gen F (a : E)) := by
    have : algebraMap F K g.leadingCoeff ≠ 0 := by simpa using hg0
    rw [Polynomial.map_mul, eval_mul, map_C, eval_C, map_inv₀, ← hc]
    field_simp
  have hu0 := right_ne_zero_of_mul (hcg ▸ c.ne_zero)
  obtain rfl : c = Units.map (algebraMap F K : F →* K)
      (Units.mk0 _ (leadingCoeff_ne_zero.mpr hg0)) * Units.mk0 _ hu0 := Units.ext hcg
  rw [symbol_mul_right, map_add, apply_symbol_algebraMap_right hT hF, zero_add]
  exact apply_symbol_eval_monic hT hF (fun E _ _ _ b c hb ↦ ih _ hb b c rfl) hg0 hg _
    (hmonic.map _) (Polynomial.map_dvd _ hdvd) _ rfl

end Vanishing

/-- **The norm on `K₂` is determined by the projection formula.** Let `T_E : K₂(E) → A` be given
for every finite extension `E / F`, with `T_E {a, b} = T_K {a, N_{E/K}(b)}` whenever
`F ⊆ K ⊆ E`, `a ∈ Kˣ` and `b ∈ Eˣ`. Then `T_F (N_{E/F} x) = T_E x` for every finite extension
`E / F` and every `x ∈ K₂(E)`. -/
theorem apply_transfer_of_apply_symbol_algebraMap
    (hT : ∀ (K E : Type u) [Field K] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional F E] (a : Kˣ) (b : Eˣ),
      T E (symbol (Units.map (algebraMap K E : K →* E) a) b) =
        T K (symbol a (Algebra.normUnits K b)))
    (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] (x : MilnorK.degree E 2) :
    T F (MilnorK.degreeTwoEquiv F (MilnorK.transfer F E 2 x)) =
      T E (MilnorK.degreeTwoEquiv E x) := by
  let N (K : Type u) [Field K] [Algebra F K] : SymbolGroup K →+ SymbolGroup F :=
    ((MilnorK.degreeTwoEquiv F).toLinearMap ∘ₗ MilnorK.transfer F K 2 ∘ₗ
      (MilnorK.degreeTwoEquiv K).symm.toLinearMap).toAddMonoidHom
  let D (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] : SymbolGroup K →+ A :=
    T K - (T F).comp (N K)
  have hD : D E = 0 := by
    refine addMonoidHom_ext fun a b ↦ apply_symbol_eq_zero (T := D) ?_ ?_ a b
    · intro K L _ _ _ _ _ _ _ _ a b
      have : N L (symbol (Units.map (algebraMap K L : K →* L) a) b) =
          N K (symbol a (Algebra.normUnits K b)) := by
        rw [← MilnorK.degreeTwoEquiv_transfer_degreeTwoEquiv_symm_symbol_algebraMap]
        -- both sides are now norms to `F`, which transitivity of the norm identifies
        simp [N, -MilnorK.degreeTwoEquiv_transfer_degreeTwoEquiv_symm_symbol_algebraMap]
      simp [D, hT K L, this]
    · ext x
      simp [D, N]
  have := DFunLike.congr_fun hD (MilnorK.degreeTwoEquiv E x)
  exact (sub_eq_zero.mp (by simpa [D, N] using this)).symm

end TauCeti.SymbolGroup
