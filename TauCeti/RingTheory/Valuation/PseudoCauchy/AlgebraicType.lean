/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PseudoCauchy.Basic
import TauCeti.Order.Filter.Germ.Valuation

/-!
# Pseudo-Cauchy families of algebraic and of transcendental type

Let `v` be a valuation on a field `K` and `a : ι → K` a pseudo-Cauchy family indexed by a linear
order without a largest element. Along `a` the values `v (f (a i))` of a polynomial `f` are
eventually constant or eventually strictly decreasing. The family is of *algebraic type*
(`Valuation.IsOfAlgebraicType`) when they decrease for some `f`, and of *transcendental type*
otherwise. For a family of algebraic type, a monic polynomial of least degree with decreasing
values is a *minimal polynomial* of the family (`Valuation.IsPseudoMinpoly`).

The type decides how a pseudolimit of `a` can be adjoined to `K` without changing the value group
and the residue field: as a transcendental element, or as a root of a minimal polynomial.

## Main results

* `Valuation.IsPseudoCauchy.polynomial_eval`: a nonconstant polynomial maps pseudo-Cauchy families
  to pseudo-Cauchy families.
* `Valuation.IsPseudoCauchy.exists_valuation_eval_eq_or_isPseudoLimit_zero`: the values
  `v (f (a i))` are eventually constant or eventually strictly decreasing.
* `Valuation.IsPseudoLimit.isOfAlgebraicType`: a family with a pseudolimit in `K` is of algebraic
  type. By `Valuation.IsPseudoLimit.isOfAlgebraicType_of_isAlgebraic`, so is a family with a
  pseudolimit in an extension that is algebraic over `K`.
* `Valuation.IsPseudoLimit.exists_map_aeval_sub_lt`: if `x` is a pseudolimit of `a` in an extension
  and `g` is a nonzero polynomial whose values `v (g (a i))` do not decrease, then `g (a i)`
  eventually approximates `g x` better than to its own size.
* `Valuation.IsPseudoMinpoly.irreducible`: a minimal polynomial of a pseudo-Cauchy family is
  irreducible.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014, §4.1 (Proposition 4.7 and
  Corollary 4.8).
* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321.
-/

public section

open Filter Polynomial

namespace Valuation

variable {K L Γ₀ Γ₁ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrder ι]
  {v : Valuation K Γ₀} {a : ι → K} {f g : K[X]}

/-! ### Polynomials along a pseudo-Cauchy family -/

/-- **Proposition 4.7 of van den Dries.** A nonconstant polynomial `f` maps a pseudo-Cauchy family
indexed by a linear order without a largest element to a pseudo-Cauchy family. No pseudolimit of
the family is needed; compare `Valuation.IsPseudoLimit.polynomial_eval`. -/
theorem IsPseudoCauchy.polynomial_eval [NoMaxOrder ι] (ha : v.IsPseudoCauchy a)
    (hf : 0 < f.natDegree) : v.IsPseudoCauchy fun i ↦ f.eval (a i) := by
  obtain ⟨i₀, h⟩ := isPseudoCauchy_def.1 ha
  have : Nonempty ι := ⟨i₀⟩
  -- In the ultrapower of `K` along an ultrafilter of final segments, the germ of `a` is a
  -- pseudolimit of the constants `a i`.
  let φ : Ultrafilter ι := Ultrafilter.of atTop
  have hφ : (φ : Filter ι) ≤ atTop := Ultrafilter.of_le atTop
  let c : K →+* Germ (φ : Filter ι) K :=
    (Germ.coeRingHom (φ : Filter ι)).comp (Pi.constRingHom ι K)
  let w := v.germ φ
  have hw (x y : K) : w (c x) < w (c y) ↔ v x < v y :=
    (v.germ_coe_lt_germ_coe φ (fun _ ↦ x) fun _ ↦ y).trans eventually_const
  have hlim : w.IsPseudoLimit (fun i ↦ c (a i)) (a : Germ (φ : Filter ι) K) := by
    refine isPseudoLimit_def.2 ⟨i₀, fun i j hi hij ↦ ?_⟩
    refine (v.germ_coe_lt_germ_coe φ (fun k ↦ a k - a j) fun k ↦ a k - a i).2 ?_
    filter_upwards [hφ (eventually_gt_atTop j)] with k hk
    rw [← sub_add_sub_cancel (a k) (a j) (a i), v.map_add_eq_of_lt_right (h i j k hi hij hk)]
    exact h i j k hi hij hk
  have := (hlim.polynomial_eval (f := f.map c) (by rwa [natDegree_map])).isPseudoCauchy
  simpa only [isPseudoCauchy_def, eval_map_apply, ← _root_.map_sub, hw] using this

/-- **Corollary 4.8 of van den Dries.** Along a pseudo-Cauchy family `a` indexed by a linear order
without a largest element, the values `v (f (a i))` of a polynomial `f` are eventually constant,
or eventually strictly decreasing, that is, `0` is a pseudolimit of `f (a i)`. -/
theorem IsPseudoCauchy.exists_valuation_eval_eq_or_isPseudoLimit_zero [NoMaxOrder ι]
    (ha : v.IsPseudoCauchy a) (f : K[X]) :
    (∃ i₀, ∀ i, i₀ ≤ i → v (f.eval (a i)) = v (f.eval (a i₀))) ∨
      v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · obtain ⟨i₀, -⟩ := isPseudoCauchy_def.1 ha
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hf
    exact Or.inl ⟨i₀, fun i _ ↦ by simp⟩
  · exact (ha.polynomial_eval hf).exists_valuation_eq_or_isPseudoLimit_zero

/-! ### Algebraic and transcendental type -/

/-- A pseudo-Cauchy family `a` in a valued field `K` is *of algebraic type* over `K` when the values
`v (f (a i))` are eventually strictly decreasing for some polynomial `f` over `K`, that is, when `0`
is a pseudolimit of `f (a i)`. A pseudo-Cauchy family that is not of algebraic type is *of
transcendental type*. -/
def IsOfAlgebraicType (v : Valuation K Γ₀) (a : ι → K) : Prop :=
  ∃ f : K[X], v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0

/-- Unfolding lemma for `Valuation.IsOfAlgebraicType`. -/
theorem isOfAlgebraicType_def :
    v.IsOfAlgebraicType a ↔ ∃ f : K[X], v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0 :=
  .rfl

/-- A family is not of algebraic type exactly when there is no polynomial whose values along the
family are eventually strictly decreasing. For a pseudo-Cauchy family this is transcendental
type. -/
theorem not_isOfAlgebraicType_iff :
    ¬ v.IsOfAlgebraicType a ↔ ∀ f : K[X], ¬ v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0 :=
  not_exists

/-- Equivalent valuations have the same families of algebraic type. -/
theorem IsEquiv.isOfAlgebraicType_iff {w : Valuation K Γ₁} (h : v.IsEquiv w) :
    v.IsOfAlgebraicType a ↔ w.IsOfAlgebraicType a := by
  simp only [isOfAlgebraicType_def, h.isPseudoLimit_iff]

/-- A polynomial whose values along a family are eventually strictly decreasing is not zero. -/
theorem ne_zero_of_isPseudoLimit_eval_zero [NoMaxOrder ι]
    (hf : v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0) : f ≠ 0 := by
  rintro rfl
  obtain ⟨i₀, -⟩ := isPseudoLimit_def.1 hf
  exact not_isPseudoLimit_zero_of_forall_valuation_eq (i₀ := i₀) (γ := 0) (by simp) hf

/-- `f` is a *minimal polynomial* of the family `a` for `v`: it is monic, `0` is a pseudolimit of
`f (a i)`, and no polynomial of smaller degree has this property. For a pseudo-Cauchy family it is
irreducible, but it need not be unique. -/
structure IsPseudoMinpoly (v : Valuation K Γ₀) (a : ι → K) (f : K[X]) : Prop where
  /-- A minimal polynomial is monic. -/
  monic : f.Monic
  /-- The values of a minimal polynomial along the family are eventually strictly decreasing. -/
  isPseudoLimit_zero : v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0
  /-- A minimal polynomial has the least degree among the polynomials whose values along the
  family are eventually strictly decreasing. -/
  natDegree_le ⦃g : K[X]⦄ (hg : v.IsPseudoLimit (fun i ↦ g.eval (a i)) 0) :
    f.natDegree ≤ g.natDegree

/-- A family with a minimal polynomial is of algebraic type. -/
theorem IsPseudoMinpoly.isOfAlgebraicType (hf : v.IsPseudoMinpoly a f) : v.IsOfAlgebraicType a :=
  ⟨f, hf.isPseudoLimit_zero⟩

/-- Every family of algebraic type has a minimal polynomial. -/
theorem IsOfAlgebraicType.exists_isPseudoMinpoly [NoMaxOrder ι] (h : v.IsOfAlgebraicType a) :
    ∃ f, v.IsPseudoMinpoly a f := by
  obtain ⟨f, hf, hmin⟩ := (measure natDegree).wf.has_min
    {f : K[X] | v.IsPseudoLimit (fun i ↦ f.eval (a i)) 0} h
  have hf0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_isPseudoLimit_eval_zero hf)
  refine ⟨C f.leadingCoeff⁻¹ * f,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hf0), ?_, fun g hg ↦ ?_⟩
  · simpa using (isPseudoLimit_const_mul_iff (inv_ne_zero hf0)).2 hf
  · rw [natDegree_C_mul (inv_ne_zero hf0)]
    exact not_lt.1 (hmin g hg)

namespace IsPseudoMinpoly

/-- A minimal polynomial of a family is not constant. -/
theorem natDegree_pos [NoMaxOrder ι] (hf : v.IsPseudoMinpoly a f) : 0 < f.natDegree := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h
  obtain ⟨i₀, -⟩ := isPseudoLimit_def.1 hf.isPseudoLimit_zero
  exact not_isPseudoLimit_zero_of_forall_valuation_eq (i₀ := i₀) (γ := v c) (by simp)
    hf.isPseudoLimit_zero

/-- The values along `a` of a polynomial of smaller degree than a minimal polynomial are not
eventually strictly decreasing. -/
theorem not_isPseudoLimit_zero_of_natDegree_lt (hf : v.IsPseudoMinpoly a f)
    (hg : g.natDegree < f.natDegree) :
    ¬ v.IsPseudoLimit (fun i ↦ g.eval (a i)) 0 :=
  fun h ↦ (hf.natDegree_le h).not_gt hg

/-- A minimal polynomial of a family is not `1`. -/
theorem ne_one [NoMaxOrder ι] (hf : v.IsPseudoMinpoly a f) : f ≠ 1 := by
  rintro rfl
  simpa using hf.natDegree_pos

/-- The values along `a` of the remainder of a polynomial modulo a minimal polynomial are not
eventually strictly decreasing. -/
theorem not_isPseudoLimit_modByMonic_zero [NoMaxOrder ι] (hf : v.IsPseudoMinpoly a f) (g : K[X]) :
    ¬ v.IsPseudoLimit (fun i ↦ (g %ₘ f).eval (a i)) 0 :=
  hf.not_isPseudoLimit_zero_of_natDegree_lt (natDegree_modByMonic_lt g hf.monic hf.ne_one)

/-- A minimal polynomial of a pseudo-Cauchy family is irreducible. -/
theorem irreducible [NoMaxOrder ι] (hf : v.IsPseudoMinpoly a f) (ha : v.IsPseudoCauchy a) :
    Irreducible f := by
  refine (hf.monic.irreducible_iff_natDegree).2 ⟨hf.ne_one, fun g h hg hh hgh ↦ ?_⟩
  by_contra! hdeg
  have hadd := hg.natDegree_mul hh
  rw [hgh] at hadd
  -- The values of the two factors are eventually constant, hence so are those of `f`.
  obtain ⟨i₁, h₁⟩ := (ha.exists_valuation_eval_eq_or_isPseudoLimit_zero g).resolve_right
    (hf.not_isPseudoLimit_zero_of_natDegree_lt (by omega))
  obtain ⟨i₂, h₂⟩ := (ha.exists_valuation_eval_eq_or_isPseudoLimit_zero h).resolve_right
    (hf.not_isPseudoLimit_zero_of_natDegree_lt (by omega))
  obtain ⟨i₀, h₀⟩ := isPseudoLimit_zero_iff.1 hf.isPseudoLimit_zero
  let i := i₀ ⊔ (i₁ ⊔ i₂)
  have hi₁ : i₁ ≤ i := le_sup_left.trans le_sup_right
  have hi₂ : i₂ ≤ i := le_sup_right.trans le_sup_right
  obtain ⟨j, hij⟩ := exists_gt i
  refine (h₀ i j le_sup_left hij).ne ?_
  simp only [← hgh, eval_mul, map_mul, h₁ i hi₁, h₂ i hi₂, h₁ j (hi₁.trans hij.le),
    h₂ j (hi₂.trans hij.le)]

/-- The minimal polynomials of a family are linear exactly when the family has a pseudolimit
in `K`. -/
theorem natDegree_eq_one_iff [NoMaxOrder ι] (hf : v.IsPseudoMinpoly a f) :
    f.natDegree = 1 ↔ ∃ x, v.IsPseudoLimit a x := by
  constructor
  · intro h
    refine ⟨-f.coeff 0, isPseudoLimit_sub_const_zero_iff.1 ?_⟩
    have := hf.isPseudoLimit_zero
    rw [hf.monic.eq_X_add_C h] at this
    simpa using this
  · rintro ⟨x, hx⟩
    refine le_antisymm ?_ hf.natDegree_pos
    exact (hf.natDegree_le (g := X - C x) (by simpa using hx)).trans_eq (natDegree_X_sub_C x)

end IsPseudoMinpoly

/-! ### Pseudolimits in an extension -/

/-- If a pseudolimit `x` of `a` in an extension of `K` is a root of a nonzero polynomial `g` over
`K`, then the values `v (g (a i))` are eventually strictly decreasing. -/
theorem IsPseudoLimit.isPseudoLimit_eval_zero [NoMaxOrder ι] {w : Valuation L Γ₁}
    [v.HasExtension w] {x : L} (hx : w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x)
    (hg : g ≠ 0) (hgx : aeval x g = 0) : v.IsPseudoLimit (fun i ↦ g.eval (a i)) 0 := by
  have := hx.polynomial_aeval (natDegree_pos_of_aeval_root hg hgx fun y hy ↦ by simpa using hy)
  rw [hgx, ← map_zero (algebraMap K L)] at this
  exact isPseudoLimit_algebraMap_iff.1 this

/-- A family with a pseudolimit that is algebraic over `K`, in some extension of `K`, is of
algebraic type. -/
theorem IsPseudoLimit.isOfAlgebraicType_of_isAlgebraic [NoMaxOrder ι] {w : Valuation L Γ₁}
    [v.HasExtension w] {x : L} (hx : w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x)
    (halg : IsAlgebraic K x) : v.IsOfAlgebraicType a :=
  let ⟨g, hg, hgx⟩ := halg
  ⟨g, hx.isPseudoLimit_eval_zero hg hgx⟩

/-- A family with a pseudolimit in `K` is of algebraic type. Hence a pseudo-Cauchy family of
transcendental type has no pseudolimit in `K`. -/
theorem IsPseudoLimit.isOfAlgebraicType {x : K} (hx : v.IsPseudoLimit a x) :
    v.IsOfAlgebraicType a :=
  ⟨X - C x, by simpa using hx⟩

/-- Let `x` be a pseudolimit of `a` in an extension of `K`, and let `g` be a nonzero polynomial
over `K` whose values `v (g (a i))` are not eventually strictly decreasing. Then eventually
`g (a i)` approximates `g x` better than to its own size. -/
theorem IsPseudoLimit.exists_map_aeval_sub_lt [NoMaxOrder ι] {w : Valuation L Γ₁}
    [v.HasExtension w] {x : L} (hx : w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x)
    (hg₀ : g ≠ 0) (hg : ¬ v.IsPseudoLimit (fun i ↦ g.eval (a i)) 0) :
    ∃ i₀, ∀ i, i₀ ≤ i → w (aeval x g - algebraMap K L (g.eval (a i))) < w (aeval x g) := by
  rcases Nat.eq_zero_or_pos g.natDegree with hdeg | hdeg
  · obtain ⟨i₀, -⟩ := isPseudoLimit_def.1 hx
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hdeg
    refine ⟨i₀, fun i _ ↦ ?_⟩
    simpa [pos_iff_ne_zero] using hg₀
  · have hgx := hx.polynomial_aeval hdeg
    obtain ⟨i₀, h | h⟩ := hgx.exists_forall_lt_or_forall_gt (w (aeval x g))
    · exact ⟨i₀, h⟩
    · refine absurd (isPseudoLimit_algebraMap_iff (v := w).1 ?_) hg
      rw [map_zero]
      exact (hgx.isPseudoLimit_iff 0).2 ⟨i₀, by simpa using h⟩

/-- Let `x` be a pseudolimit of `a` in an extension of `K`, and let `g` be a polynomial over `K`
whose values `v (g (a i))` are not eventually strictly decreasing. Then `g x` eventually has the
value of `g (a i)`. -/
theorem IsPseudoLimit.exists_map_aeval_eq [NoMaxOrder ι] {w : Valuation L Γ₁}
    [v.HasExtension w] {x : L} (hx : w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x)
    (hg : ¬ v.IsPseudoLimit (fun i ↦ g.eval (a i)) 0) :
    ∃ i₀, ∀ i, i₀ ≤ i → w (aeval x g) = w (algebraMap K L (g.eval (a i))) := by
  rcases eq_or_ne g 0 with rfl | hg₀
  · obtain ⟨i₀, -⟩ := isPseudoLimit_def.1 hx
    exact ⟨i₀, fun i _ ↦ by simp⟩
  · obtain ⟨i₀, h⟩ := hx.exists_map_aeval_sub_lt hg₀ hg
    exact ⟨i₀, fun i hi ↦ (w.map_eq_of_sub_lt (w.map_sub_swap _ _ ▸ h i hi)).symm⟩

end Valuation
