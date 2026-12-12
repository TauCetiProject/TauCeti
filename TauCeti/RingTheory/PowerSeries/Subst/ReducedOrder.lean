/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Subst.Subring
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The reduced order of a series in `𝒪⟦y⟧`

Let `𝒪` be a subring of a commutative ring `K`, let `y ∈ K⟦X⟧` have zero constant term, and let
`φ : 𝒪 →+* k` be a ring homomorphism to a commutative ring `k`. Every element `f` of the ring
`𝒪⟦y⟧ = PowerSeries.substSubring 𝒪 y hy₀` is `g (y)` for some `g ∈ 𝒪⟦X⟧`, and for exactly one when
`g ↦ g (y)` is injective on `𝒪⟦X⟧`: for instance when `coeff 1 y` is a unit
(`PowerSeries.subst_map_subtype_injective_of_isUnit`), or when `K` has no zero divisors and
`y ≠ 0` (`PowerSeries.subst_map_subtype_injective`). The **reduced order**
`PowerSeries.reducedOrder φ y f` is the order of the series `φ(g)` obtained by applying `φ` to
the coefficients of `g`: the order of `f` *in the parameter `y`* after reduction along `φ`. The
case of interest is a local ring `𝒪` (the integers of `ℂ_p`, say) with `φ` the residue map to the
residue field, where the reduced order is the order in `y` modulo the maximal ideal.

The definition is the infimum of the orders of the reductions of all representatives `g` with
`g (y) = f`; it is `⊤` for `f ∉ 𝒪⟦y⟧` (`PowerSeries.reducedOrder_eq_top_of_notMem`), and it is
`n` when all representatives reduce to series of order `n`
(`PowerSeries.reducedOrder_eq_of_forall`). In particular, when `g ↦ g (y)` is injective, for
`f = g (y)` it is the order of `φ(g)` (`PowerSeries.reducedOrder_map_subtype_subst`). Formal
substitution of `y` is only meaningful for `y` without constant term (as in `substSubring`), so the
reduced order is defined to be `⊤` for every other `y`
(`PowerSeries.reducedOrder_of_constantCoeff_ne_zero`).

When `g ↦ g (y)` is injective and `k` has no zero divisors, the reduced order turns products into
sums and substitutions into products, like the order of power series over a domain:

* `PowerSeries.reducedOrder_mul`, `PowerSeries.reducedOrder_pow`: `ord(f g) = ord f + ord g` on
  `𝒪⟦y⟧`, and `ord(fⁿ) = n • ord f`.
* `PowerSeries.reducedOrder_subst`: for `T ∈ 𝒪⟦y⟧` without constant term and `g ∈ 𝒪⟦X⟧`,
  `ord(g (T)) = ord T * ord(φ(g))`.
* `PowerSeries.reducedOrder_rescale`: if `y (a X) ∈ 𝒪⟦y⟧`, then
  `ord(f (a X)) = ord(y (a X)) * ord f` for `f ∈ 𝒪⟦y⟧`; hence
  `PowerSeries.reducedOrder_rescale_mul` and `PowerSeries.reducedOrder_rescale_pow`: the order of
  `y (a X)` is multiplicative in `a`, among the `a` with `y (a X) ∈ 𝒪⟦y⟧`.

The small values are read off the first coefficients, with no injectivity condition
(`PowerSeries.reducedOrder_eq_zero_iff`, `PowerSeries.reducedOrder_one`,
`PowerSeries.reducedOrder_self`, `PowerSeries.reducedOrder_eq_one`).

For a CM elliptic curve with formal parameter `y` and `φ` the residue map, `o(α)` is the order in
`y` of the representative of `y (α X)` after reduction along `φ`, and the multiplicativity above is
the rule `o(α β) = o(α) o(β)` for it. When the reduction of the multiplication by `α` is a nonzero
isogeny, `o(α)` is its inseparable degree; for `α = 0` the reduced representative is `0` and
`o(α) = ⊤`.

## Provenance

The definition and its rules follow `New.CMLattice.reducedOrder`,
`New.CMLattice.reducedOrder_subst_translatedY`, `New.CMLattice.reducedOrder_mul`,
`New.CMLattice.reducedOrder_subst`, `New.CMLattice.reducedOrder_eq_zero`,
`New.CMLattice.reducedOrder_eq_one`, `New.CMLattice.reducedOrder_rescale`,
`New.CMLattice.insepDegree_mul` and `New.CMLattice.insepDegree_pow` in
`src/Lib/CM/FormalGroup/InseparableDegree.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the Taylor series
of a CM lattice over the integers of `ℂ_[p]` and their residue map to any series `y` without
constant term on which `g ↦ g (y)` is injective, and any ring homomorphism `φ` to a ring without
zero divisors. The definition here is an infimum over representatives, in place of a choice of
one.
-/

public section

namespace PowerSeries

variable {K k : Type*} [CommRing K] [CommRing k] {𝒪 : Subring K} {y : K⟦X⟧}

open scoped Classical in
/-- The **reduced order** of `f` in the parameter `y` along `φ : 𝒪 →+* k`: the order of `φ(g)`,
the series `g ∈ 𝒪⟦X⟧` with `g (y) = f` reduced coefficientwise along `φ`. It is the infimum over
all such `g`, so it is `⊤` when `f ∉ 𝒪⟦y⟧`; when `g ↦ g (y)` is injective the representative is
unique (`PowerSeries.reducedOrder_map_subtype_subst`). Substitution of `y` is only formal when `y`
has no constant term, so the reduced order is `⊤` for every other `y`. -/
noncomputable def reducedOrder (φ : 𝒪 →+* k) (y f : K⟦X⟧) : ℕ∞ :=
  if constantCoeff y = 0 then ⨅ (g : 𝒪⟦X⟧) (_ : (g.map 𝒪.subtype).subst y = f), (g.map φ).order
  else ⊤

/-- Unfolding lemma for `PowerSeries.reducedOrder`, for `y` without constant term. -/
theorem reducedOrder_def (hy₀ : constantCoeff y = 0) (φ : 𝒪 →+* k) (f : K⟦X⟧) :
    reducedOrder φ y f = ⨅ (g : 𝒪⟦X⟧) (_ : (g.map 𝒪.subtype).subst y = f), (g.map φ).order :=
  ite_eq_left hy₀ ..

/-- If `y` has a nonzero constant term, every reduced order in `y` is `⊤`. -/
theorem reducedOrder_of_constantCoeff_ne_zero (hy₀ : constantCoeff y ≠ 0) (φ : 𝒪 →+* k)
    (f : K⟦X⟧) : reducedOrder φ y f = ⊤ :=
  ite_eq_right hy₀ ..

/-- The reduced order is at most the order of the reduction of any representative. -/
theorem reducedOrder_le (hy₀ : constantCoeff y = 0) (φ : 𝒪 →+* k) {f : K⟦X⟧} {g : 𝒪⟦X⟧}
    (hg : (g.map 𝒪.subtype).subst y = f) : reducedOrder φ y f ≤ (g.map φ).order := by
  rw [reducedOrder_def hy₀]
  exact iInf_le_of_le g (iInf_le_of_le hg le_rfl)

/-- A lower bound for the reduced order is a lower bound for the orders of the reductions of all
representatives. -/
theorem le_reducedOrder_iff (hy₀ : constantCoeff y = 0) (φ : 𝒪 →+* k) {f : K⟦X⟧} {n : ℕ∞} :
    n ≤ reducedOrder φ y f ↔
      ∀ g : 𝒪⟦X⟧, (g.map 𝒪.subtype).subst y = f → n ≤ (g.map φ).order := by
  refine ⟨fun h g hg ↦ h.trans (reducedOrder_le hy₀ φ hg), fun h ↦ ?_⟩
  rw [reducedOrder_def hy₀]
  exact le_iInf₂ h

/-- If all representatives of `f ∈ 𝒪⟦y⟧` reduce to series of the same order `n`, then the reduced
order of `f` is `n`. -/
theorem reducedOrder_eq_of_forall {hy₀ : constantCoeff y = 0} (φ : 𝒪 →+* k) {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) {n : ℕ∞}
    (h : ∀ g : 𝒪⟦X⟧, (g.map 𝒪.subtype).subst y = f → (g.map φ).order = n) :
    reducedOrder φ y f = n := by
  obtain ⟨g, hg⟩ := mem_substSubring_iff.1 hf
  exact le_antisymm ((reducedOrder_le hy₀ φ hg).trans_eq (h g hg))
    ((le_reducedOrder_iff hy₀ φ).2 fun g' hg' ↦ (h g' hg').ge)

/-- Outside `𝒪⟦y⟧` the reduced order is `⊤`. -/
theorem reducedOrder_eq_top_of_notMem {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf : f ∉ substSubring 𝒪 y hy₀) (φ : 𝒪 →+* k) : reducedOrder φ y f = ⊤ := by
  simp only [reducedOrder_def hy₀, iInf_eq_top]
  exact fun g hg ↦ absurd (mem_substSubring_iff.2 ⟨g, hg⟩) hf

/-- If `g ↦ g (y)` is injective on `𝒪⟦X⟧` (for instance if `coeff 1 y` is a unit, by
`PowerSeries.subst_map_subtype_injective_of_isUnit`), the reduced order of `g (y)` is the order of
the reduction `φ(g)` of `g`. -/
theorem reducedOrder_map_subtype_subst (hy₀ : constantCoeff y = 0)
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) (g : 𝒪⟦X⟧) :
    reducedOrder φ y ((g.map 𝒪.subtype).subst y) = (g.map φ).order :=
  reducedOrder_eq_of_forall (hy₀ := hy₀) φ (mem_substSubring_iff.2 ⟨g, rfl⟩) fun g' hg' ↦ by
    rw [hinj hg']

/-- A representative `g` of `f ∈ 𝒪⟦y⟧` has the constant term of `f`. -/
private theorem constantCoeff_eq_of_map_subtype_subst_eq (hy₀ : constantCoeff y = 0)
    {f : K⟦X⟧} {g : 𝒪⟦X⟧} (hg : (g.map 𝒪.subtype).subst y = f) :
    ((constantCoeff g : 𝒪) : K) = constantCoeff f :=
  (constantCoeff_map_subtype_subst hy₀ g).symm.trans (congrArg constantCoeff hg)

/-- An element of `𝒪⟦y⟧` has reduced order `0` exactly when its constant term, an element of `𝒪`,
does not reduce to `0`. -/
theorem reducedOrder_eq_zero_iff {hy₀ : constantCoeff y = 0} (φ : 𝒪 →+* k) {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) :
    reducedOrder φ y f = 0 ↔ φ ⟨constantCoeff f, constantCoeff_mem_of_mem_substSubring hf⟩ ≠ 0 := by
  -- every representative of `f` reduces to a series with constant term `φ (constantCoeff f)`
  have hc (g : 𝒪⟦X⟧) (hg : (g.map 𝒪.subtype).subst y = f) : constantCoeff (g.map φ) =
      φ ⟨constantCoeff f, constantCoeff_mem_of_mem_substSubring hf⟩ := by
    rw [constantCoeff_map]
    exact congrArg φ (Subtype.ext (constantCoeff_eq_of_map_subtype_subst_eq hy₀ hg))
  obtain ⟨g, hg⟩ := mem_substSubring_iff.1 hf
  refine ⟨fun h0 hφ ↦ ?_, fun hφ ↦ nonpos_iff_eq_zero.1 ((reducedOrder_le hy₀ φ hg).trans_eq ?_)⟩
  · have h1 : 1 ≤ reducedOrder φ y f := (le_reducedOrder_iff hy₀ φ).2 fun g' hg' ↦
      one_le_order_iff_constCoeff_eq_zero.2 (by rw [hc g' hg', hφ])
    rw [h0] at h1
    exact absurd h1 (by norm_num)
  · by_contra h
    exact hφ (by rw [← hc g hg]; exact order_ne_zero_iff_constCoeff_eq_zero.1 h)

/-- The constant series `1` has reduced order `0`. -/
theorem reducedOrder_one [Nontrivial k] (hy₀ : constantCoeff y = 0) (φ : 𝒪 →+* k) :
    reducedOrder φ y 1 = 0 := by
  refine (reducedOrder_eq_zero_iff φ (one_mem (substSubring 𝒪 y hy₀))).2 ?_
  rw [show (⟨constantCoeff (1 : K⟦X⟧), _⟩ : 𝒪) = 1 from Subtype.ext (map_one _), map_one]
  exact one_ne_zero

/-- The parameter `y` itself has reduced order `1`. -/
theorem reducedOrder_self [Nontrivial k] (hy₀ : constantCoeff y = 0) (φ : 𝒪 →+* k) :
    reducedOrder φ y y = 1 := by
  refine le_antisymm ((reducedOrder_le hy₀ φ (g := X) ?_).trans_eq ?_)
    ((le_reducedOrder_iff hy₀ φ).2 fun g hg ↦ one_le_order_iff_constCoeff_eq_zero.2 ?_)
  · rw [map_X, subst_X (HasSubst.of_constantCoeff_zero' hy₀)]
  · rw [map_X, order_X]
  · rw [constantCoeff_map,
      Subtype.val_injective ((constantCoeff_eq_of_map_subtype_subst_eq hy₀ hg).trans hy₀ :
        ((constantCoeff g : 𝒪) : K) = ((0 : 𝒪) : K)), map_zero]

/-- An element of `𝒪⟦y⟧` without constant term whose linear coefficient does not reduce to `0`
has reduced order `1`. Here `coeff 1 y` lies in `𝒪`, so the linear coefficient does too. -/
theorem reducedOrder_eq_one {hy₀ : constantCoeff y = 0} (hy₁' : coeff 1 y ∈ 𝒪) (φ : 𝒪 →+* k)
    {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) (hf₀ : constantCoeff f = 0)
    (hf₁ : φ ⟨coeff 1 f, coeff_one_mem_of_mem_substSubring hy₁' hf⟩ ≠ 0) :
    reducedOrder φ y f = 1 := by
  refine reducedOrder_eq_of_forall φ hf fun g hg ↦ ?_
  subst hg
  have hg₀ : constantCoeff g = 0 :=
    Subtype.val_injective ((constantCoeff_map_subtype_subst hy₀ g).symm.trans hf₀)
  -- the linear coefficient of `g (y)` is `coeff 1 g * coeff 1 y`
  have hc : (⟨coeff 1 ((g.map 𝒪.subtype).subst y), coeff_one_mem_of_mem_substSubring hy₁' hf⟩ : 𝒪) =
      coeff 1 g * ⟨coeff 1 y, hy₁'⟩ :=
    Subtype.ext (by simp [coeff_one_subst hy₀])
  rw [hc, map_mul] at hf₁
  rw [← Nat.cast_one, order_eq_nat]
  refine ⟨by simpa [coeff_map] using left_ne_zero_of_mul hf₁, fun i hi ↦ ?_⟩
  rw [Nat.lt_one_iff.1 hi, coeff_zero_eq_constantCoeff_apply, constantCoeff_map, hg₀, map_zero]

section NoZeroDivisors

variable [NoZeroDivisors k]

/-- **The reduced order is additive** on `𝒪⟦y⟧`. -/
theorem reducedOrder_mul {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y) (φ : 𝒪 →+* k)
    {f g : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) (hg : g ∈ substSubring 𝒪 y hy₀) :
    reducedOrder φ y (f * g) = reducedOrder φ y f + reducedOrder φ y g := by
  obtain ⟨u, rfl⟩ := mem_substSubring_iff.1 hf
  obtain ⟨v, rfl⟩ := mem_substSubring_iff.1 hg
  rw [← subst_mul (HasSubst.of_constantCoeff_zero' hy₀), ← map_mul,
    reducedOrder_map_subtype_subst hy₀ hinj, reducedOrder_map_subtype_subst hy₀ hinj,
    reducedOrder_map_subtype_subst hy₀ hinj, map_mul, order_mul]

/-- The reduced order of a power is the multiple of the reduced order. -/
theorem reducedOrder_pow [Nontrivial k] {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) (n : ℕ) :
    reducedOrder φ y (f ^ n) = n • reducedOrder φ y f := by
  induction n with
  | zero => rw [pow_zero, zero_smul, reducedOrder_one hy₀ φ]
  | succ n ih => rw [pow_succ, reducedOrder_mul hinj φ (pow_mem hf n) hf, ih, succ_nsmul]

/-- **Substitution multiplies reduced orders.** For `T ∈ 𝒪⟦y⟧` without constant term and
`g ∈ 𝒪⟦X⟧`, the reduced order of `g (T)` is that of `T` times the order of `φ(g)`. -/
theorem reducedOrder_subst {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) {T : K⟦X⟧} (hT : T ∈ substSubring 𝒪 y hy₀) (hT₀ : constantCoeff T = 0)
    (g : 𝒪⟦X⟧) :
    reducedOrder φ y ((g.map 𝒪.subtype).subst T) = reducedOrder φ y T * (g.map φ).order := by
  obtain ⟨u, rfl⟩ := mem_substSubring_iff.1 hT
  have hu₀ : constantCoeff u = 0 :=
    Subtype.val_injective ((constantCoeff_map_subtype_subst hy₀ u).symm.trans hT₀)
  have hmap : PowerSeries.map φ (g.subst u) = (g.map φ).subst (u.map φ) :=
    map_subst (HasSubst.of_constantCoeff_zero' hu₀) g
  rw [map_subtype_subst_map_subtype_subst hy₀ hu₀, reducedOrder_map_subtype_subst hy₀ hinj,
    reducedOrder_map_subtype_subst hy₀ hinj, hmap,
    order_subst (by rw [constantCoeff_map, hu₀, map_zero])]

/-- **Rescaling multiplies reduced orders.** If `y (a X) ∈ 𝒪⟦y⟧`, then for `f ∈ 𝒪⟦y⟧` the reduced
order of `f (a X)` is that of `y (a X)` times that of `f`. -/
theorem reducedOrder_rescale {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) {a : K} (ha : rescale a y ∈ substSubring 𝒪 y hy₀) {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) :
    reducedOrder φ y (rescale a f) = reducedOrder φ y (rescale a y) * reducedOrder φ y f := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [rescale_subst (HasSubst.of_constantCoeff_zero' hy₀),
    reducedOrder_subst hinj φ ha (by rw [constantCoeff_rescale, hy₀]) g,
    reducedOrder_map_subtype_subst hy₀ hinj]

/-- **The reduced order of `y (a X)` is multiplicative in `a`**, among the `a` with
`y (a X) ∈ 𝒪⟦y⟧`. -/
theorem reducedOrder_rescale_mul {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) {a b : K} (ha : rescale a y ∈ substSubring 𝒪 y hy₀)
    (hb : rescale b y ∈ substSubring 𝒪 y hy₀) :
    reducedOrder φ y (rescale (a * b) y) =
      reducedOrder φ y (rescale a y) * reducedOrder φ y (rescale b y) := by
  rw [rescale_mul, RingHom.comp_apply, reducedOrder_rescale hinj φ hb ha, mul_comm]

/-- The reduced order of `y (aⁿ X)` is the `n`-th power of that of `y (a X)`, when
`y (a X) ∈ 𝒪⟦y⟧`. -/
theorem reducedOrder_rescale_pow [Nontrivial k] {hy₀ : constantCoeff y = 0}
    (hinj : Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y)
    (φ : 𝒪 →+* k) {a : K} (ha : rescale a y ∈ substSubring 𝒪 y hy₀)
    (n : ℕ) : reducedOrder φ y (rescale (a ^ n) y) = reducedOrder φ y (rescale a y) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, rescale_one, RingHom.id_apply, reducedOrder_self hy₀ φ]
  | succ n ih =>
    -- `y (aⁿ X) ∈ 𝒪⟦y⟧`, by rescaling `y (a X)` repeatedly
    have hmem : ∀ m : ℕ, rescale (a ^ m) y ∈ substSubring 𝒪 y hy₀ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, rescale_mul, RingHom.comp_apply]
        exact rescale_mem_substSubring ha ihm
    rw [pow_succ, reducedOrder_rescale_mul hinj φ (hmem n) ha, ih, pow_succ]

end NoZeroDivisors

end PowerSeries
