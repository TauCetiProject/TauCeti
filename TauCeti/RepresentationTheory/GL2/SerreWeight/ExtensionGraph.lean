/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import TauCeti.RepresentationTheory.GL2.SerreWeight.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.SignedPerm
import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic

/-!
# Extension-graph coordinates on Serre weights of `GL₂`

Let `x` be a class of weights `(aᵢ, bᵢ)`, `i ∈ ℤ/f`, for `GL₂` of a field with `p ^ f` elements,
with root coordinate `rᵢ = aᵢ - bᵢ`. The translation map `ω ↦ x.translate ω`, written `t_λ(ω)` in
the literature for `x` the class of `λ`, attaches a class of weights to each point `ω` of the
lattice `ℤ^{ℤ/f}`. Write `ωᵢ = 2 nᵢ + δᵢ` with `δᵢ ∈ {0, 1}`; the `i`-th pair of `t_λ(ω)` is

* `(aᵢ + nᵢ + δᵢ, bᵢ - nᵢ)` if `ωᵢ₊₁` is even;
* `(bᵢ - 1 - nᵢ, aᵢ + nᵢ + δᵢ - p + 1)` if `ωᵢ₊₁` is odd.

It turns questions about Serre weights into questions about the lattice, in which two points are
joined by an edge when they differ by a unit vector. For regular weights and `(p, f) ≠ (2, 1)` these
edges are where nontrivial extensions of representations of `GL₂(𝔽_q)` occur, whence the name
extension graph. For `(p, f) = (2, 1)` the only regular weight is the trivial representation, which
has a nontrivial extension by itself although no point is adjacent to itself. These statements about
extensions are not proved here.

This file proves that `x.translate` maps `ℤ^{ℤ/f}` onto the classes with the same central character
as `x`, bijectively if `p ≠ 1`, that it carries the box `0 ≤ rᵢ + ωᵢ ≤ p - 2` onto the regular ones
among them, and that changing the origin `x` to `x.translate ω` amounts to an automorphism of the
graph.

## Main definitions

* `TauCeti.extensionGraph f`: the graph on `ℤ^{ℤ/f}` whose edges join `ω` to `ω ± ηᵢ`, for `ηᵢ` the
  unit vectors.
* `TauCeti.GL2WeightClass.translate`: the translation map.
* `TauCeti.GL2WeightClass.translateDomain`: the `ω` with `0 ≤ rᵢ + ωᵢ ≤ p - 2` for all `i`.
* `TauCeti.extensionGraphOriginChange ω`: the graph automorphism `ω' ↦ w ω' + ω`, where `w` is the
  vector of signs `(-1)^{ωᵢ₊₁}`.
* `TauCeti.extensionGraphBox f`: the vectors with entries in `{0, 1}`; for `f ≠ 0` these are the
  sums of distinct unit vectors.

## Main results

* `TauCeti.GL2WeightClass.isRegular_translate_iff`: `x.translate ω` is regular exactly when `ω` lies
  in `x.translateDomain`.
* `TauCeti.GL2WeightClass.translate_add_rootLift`: translating the origin by the root lattice.
* `TauCeti.GL2WeightClass.translate_translate`: change of origin.
* `TauCeti.GL2WeightClass.translate_injective`, `TauCeti.GL2WeightClass.range_translate`: the
  translation map is injective for `p ≠ 1`, and its image is a central character class.
* `TauCeti.GL2WeightClass.image_translateDomain`: the image of the domain consists of the regular
  classes with the given central character.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), §2.4: equation (14), Lemmas 2.4.4 and 2.4.6 and
  Remark 2.4.7.
-/

public section

namespace TauCeti

variable {p f : ℕ}

/-! ### The graph -/

/-- The extension graph: the lattice `ℤ^{ℤ/f}`, in which two points are adjacent when they differ
by a unit vector. -/
def extensionGraph (f : ℕ) : SimpleGraph (ZMod f → ℤ) :=
  SimpleGraph.circulantGraph (Set.range fun i ↦ Pi.single i 1)

/-- The neighbours of `ω` in the extension graph are the points `ω ± ηᵢ`. -/
theorem extensionGraph_adj {ω ω' : ZMod f → ℤ} :
    (extensionGraph f).Adj ω ω' ↔ ∃ i, ω' = ω + Pi.single i 1 ∨ ω' = ω - Pi.single i 1 := by
  have hne (h : ∃ i, ω' = ω + Pi.single i 1 ∨ ω' = ω - Pi.single i 1) : ω ≠ ω' := by
    rintro rfl
    simp [eq_sub_iff_add_eq] at h
  have hiff : (∃ i : ZMod f, Pi.single i 1 = ω - ω') ∨ (∃ i : ZMod f, Pi.single i 1 = ω' - ω) ↔
      ∃ i, ω' = ω + Pi.single i 1 ∨ ω' = ω - Pi.single i 1 := by
    rw [or_comm, ← exists_or]
    refine exists_congr fun i ↦ or_congr ?_ ?_
    · rw [eq_sub_iff_add_eq', eq_comm]
    · rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  simp only [extensionGraph, SimpleGraph.circulantGraph_adj, Set.mem_range, hiff]
  exact and_iff_right_of_imp hne

/-- Adjacent points of the extension graph differ by one in exactly one coordinate. -/
theorem extensionGraph_adj_iff_abs {ω ω' : ZMod f → ℤ} :
    (extensionGraph f).Adj ω ω' ↔ ∃ i, |ω' i - ω i| = 1 ∧ ∀ j ≠ i, ω' j = ω j := by
  rw [extensionGraph_adj]
  refine exists_congr fun i ↦ ⟨?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · rintro (rfl | rfl) <;> simp +contextual
  · refine ((abs_eq zero_le_one).1 hi).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
    · ext j
      rcases eq_or_ne j i with rfl | hne
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        linarith
      · simp [hj j hne, hne]

/-- Numbering the coordinates identifies the extension graph with the nearest-neighbour graph of
the lattice `ℤ^f`. -/
def extensionGraphIso (f : ℕ) [NeZero f] : latticeGraph f ≃g extensionGraph f where
  toEquiv := (ZMod.finEquiv f).toEquiv.arrowCongr (Equiv.refl ℤ)
  map_rel_iff' {x y} := by
    -- Transport the coordinatewise description of adjacency along the numbering.
    let e := (ZMod.finEquiv f).toEquiv
    have h (i : Fin f) : (Pi.single (e i) 1 : ZMod f → ℤ) = Pi.single i 1 ∘ e.symm :=
      (Pi.single_comp_equiv e.symm i (1 : ℤ)).symm
    have hcomp (z : Fin f → ℤ) : e.arrowCongr (Equiv.refl ℤ) z = z ∘ e.symm := by
      ext j
      rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.refl_apply]
    rw [extensionGraph_adj, latticeGraph_adj_iff_exists, ← e.exists_congr_right, hcomp, hcomp]
    refine exists_congr fun i ↦ or_congr ?_ ?_
    · rw [h, ← Pi.add_comp, e.symm.surjective.injective_comp_right.eq_iff]
    · rw [h, ← Pi.sub_comp, e.symm.surjective.injective_comp_right.eq_iff]

@[simp]
theorem extensionGraphIso_apply [NeZero f] (x : Fin f → ℤ) (i : ZMod f) :
    extensionGraphIso f x i = x ((ZMod.finEquiv f).symm i) := (rfl)

@[simp]
theorem extensionGraphIso_symm_apply [NeZero f] (ω : ZMod f → ℤ) (i : Fin f) :
    (extensionGraphIso f).symm ω i = ω (ZMod.finEquiv f i) := (rfl)

/-- Change of origin in the extension graph: the automorphism `ω' ↦ w ω' + ω`, where the sign
`wᵢ` is `(-1)^{ωᵢ₊₁}`. -/
def extensionGraphOriginChange (ω : ZMod f → ℤ) : extensionGraph f ≃g extensionGraph f where
  toEquiv := (monomialEquiv (fun i ↦ (ω (i + 1)).negOnePow) (Equiv.refl _)).toEquiv.trans
    (Equiv.addRight ω)
  map_rel_iff' {x y} := by
    have h (i) : |monomialEquiv (fun i ↦ (ω (i + 1)).negOnePow) (Equiv.refl _) y i -
        monomialEquiv (fun i ↦ (ω (i + 1)).negOnePow) (Equiv.refl _) x i| = |y i - x i| := by
      rw [← Pi.sub_apply, ← map_sub, abs_monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
        Pi.sub_apply]
    simp only [extensionGraph_adj_iff_abs, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub, h]
    simp

@[simp]
theorem extensionGraphOriginChange_apply (ω ω' : ZMod f → ℤ) (i : ZMod f) :
    extensionGraphOriginChange ω ω' i = (ω (i + 1)).negOnePow * ω' i + ω i := by
  simp only [extensionGraphOriginChange, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.coe_addRight,
    Pi.add_apply, LinearEquiv.coe_toEquiv, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply]

@[simp]
theorem extensionGraphOriginChange_symm_apply (ω ω' : ZMod f → ℤ) (i : ZMod f) :
    (extensionGraphOriginChange ω).symm ω' i = (ω (i + 1)).negOnePow * (ω' i - ω i) := by
  simp only [extensionGraphOriginChange, RelIso.coe_fn_symm_mk, Equiv.symm_trans_apply,
    Equiv.addRight_symm, Equiv.coe_addRight, LinearEquiv.coe_symm_toEquiv,
    monomialEquiv_symm_apply, Int.units_inv_eq_self, Equiv.refl_apply, Pi.add_apply, Pi.neg_apply,
    sub_eq_add_neg]

/-! ### The translation map on weights -/

/-- The translation map on weights. With `ωᵢ = 2 nᵢ + δᵢ`, `δᵢ ∈ {0, 1}`, the `i`-th pair of
`l.translate p ω` is `(aᵢ + nᵢ + δᵢ, bᵢ - nᵢ)` if `ωᵢ₊₁` is even and
`(bᵢ - 1 - nᵢ, aᵢ + nᵢ + δᵢ - p + 1)` if `ωᵢ₊₁` is odd. -/
def GL2Weight.translate (p : ℕ) (l : GL2Weight f) (ω : ZMod f → ℤ) : GL2Weight f := fun i ↦
  if Even (ω (i + 1)) then ((l i).1 + ω i / 2 + ω i % 2, (l i).2 - ω i / 2)
  else ((l i).2 - 1 - ω i / 2, (l i).1 + ω i / 2 + ω i % 2 - p + 1)

namespace GL2Weight

theorem translate_apply (l : GL2Weight f) (ω : ZMod f → ℤ) (i : ZMod f) :
    l.translate p ω i =
      if Even (ω (i + 1)) then ((l i).1 + ω i / 2 + ω i % 2, (l i).2 - ω i / 2)
      else ((l i).2 - 1 - ω i / 2, (l i).1 + ω i / 2 + ω i % 2 - p + 1) := (rfl)

theorem translate_apply_of_even {l : GL2Weight f} {ω : ZMod f → ℤ} {i : ZMod f}
    (h : Even (ω (i + 1))) :
    l.translate p ω i = ((l i).1 + ω i / 2 + ω i % 2, (l i).2 - ω i / 2) :=
  (translate_apply l ω i).trans (ite_eq_left h)

theorem translate_apply_of_odd {l : GL2Weight f} {ω : ZMod f → ℤ} {i : ZMod f}
    (h : Odd (ω (i + 1))) :
    l.translate p ω i = ((l i).2 - 1 - ω i / 2, (l i).1 + ω i / 2 + ω i % 2 - p + 1) :=
  (translate_apply l ω i).trans (ite_eq_right (Int.not_even_iff_odd.2 h))

@[simp]
theorem translate_zero (l : GL2Weight f) : l.translate p 0 = l := by
  ext i <;> simp [translate_apply_of_even]

/-- The translation map on weights commutes with adding central weights. -/
theorem translate_add_central (l : GL2Weight f) (c ω : ZMod f → ℤ) :
    (l + central f c).translate p ω = l.translate p ω + central f c := by
  ext i <;> rcases Int.even_or_odd (ω (i + 1)) with h | h <;>
    simp only [translate_apply_of_even, translate_apply_of_odd, h, Pi.add_apply, central_apply,
      Prod.fst_add, Prod.snd_add] <;> ring

/-- Adding the element `(nᵢ, -nᵢ)` of the root lattice to a weight translates the coordinates by
`2n`. -/
theorem translate_add_rootLift (l : GL2Weight f) (n ω : ZMod f → ℤ) :
    (l + rootLift f n).translate p ω = l.translate p (ω + 2 • n) := by
  have hp (i) : Even ((ω + 2 • n) i) ↔ Even (ω i) := by simp [Int.even_add]
  ext i <;> rcases Int.even_or_odd (ω (i + 1)) with h | h
  all_goals
    first
    | rw [translate_apply_of_even h, translate_apply_of_even ((hp _).2 h)]
    | rw [translate_apply_of_odd h, translate_apply_of_odd
        (Int.not_even_iff_odd.1 fun h' ↦ Int.not_even_iff_odd.2 h ((hp _).1 h'))]
    simp only [two_nsmul, Pi.add_apply, rootLift_apply, Prod.fst_add, Prod.snd_add]
    omega

/-- The root coordinate of `l.translate p ω` is `rᵢ + ωᵢ` or its reflection `p - 2 - (rᵢ + ωᵢ)`,
according to the parity of `ωᵢ₊₁`. -/
theorem rootCoord_translate (l : GL2Weight f) (ω : ZMod f → ℤ) (i : ZMod f) :
    rootCoord f (l.translate p ω) i =
      if Even (ω (i + 1)) then rootCoord f l i + ω i else p - 2 - (rootCoord f l i + ω i) := by
  split_ifs with h
  · simp only [rootCoord_apply, translate_apply_of_even h]
    omega
  · simp only [rootCoord_apply, translate_apply_of_odd (Int.not_even_iff_odd.1 h)]
    omega

/-- The central coordinate changes by the vector `(δᵢ - p δᵢ₊₁)ᵢ`, for `δ` the reduction of `ω`
modulo `2`. -/
theorem centralCoord_translate (l : GL2Weight f) (ω : ZMod f → ℤ) :
    centralCoord f (l.translate p ω) =
      centralCoord f l + mulSubShift p f fun i ↦ -(ω (i + 1) % 2) := by
  ext i
  rcases Int.even_or_odd (ω (i + 1)) with h | h
  · simp only [centralCoord_apply, translate_apply_of_even h, Pi.add_apply, mulSubShift_apply,
      sub_add_cancel, Int.even_iff.1 h]
    ring
  · simp only [centralCoord_apply, translate_apply_of_odd h, Pi.add_apply, mulSubShift_apply,
      sub_add_cancel, Int.odd_iff.1 h]
    ring

/-- Change of origin on weights. The correction is the central weight of `p c - π c` for
`cᵢ = δᵢ₊₁ δ'ᵢ₊₁`, where `δ` and `δ'` are the reductions of `ω` and `ω'` modulo `2`. -/
theorem translate_extensionGraphOriginChange (l : GL2Weight f) (ω ω' : ZMod f → ℤ) :
    l.translate p (extensionGraphOriginChange ω ω') = (l.translate p ω).translate p ω' +
      central f (mulSubShift p f fun i ↦ ω (i + 1) % 2 * (ω' (i + 1) % 2)) := by
  have hpar (i) : Even (extensionGraphOriginChange ω ω' i) ↔ (Even (ω' i) ↔ Even (ω i)) := by
    rw [extensionGraphOriginChange_apply, Int.even_add]
    rcases Int.units_eq_one_or (ω (i + 1)).negOnePow with h | h <;> simp [h]
  refine eq_of_rootCoord_eq_of_centralCoord_eq (funext fun i ↦ ?_) ?_
  · rw [map_add, rootCoord_central, add_zero]
    simp only [rootCoord_translate, hpar]
    rcases Int.even_or_odd (ω (i + 1)) with h | h
    · simp only [h, extensionGraphOriginChange_apply, Int.negOnePow_even _ h, Units.val_one,
        one_mul, ite_true, iff_true]
      split_ifs <;> ring
    · simp only [Int.not_even_iff_odd.2 h, extensionGraphOriginChange_apply, Int.negOnePow_odd _ h]
      split_ifs <;> simp_all <;> ring
  · simp only [map_add, centralCoord_translate, centralCoord_central, add_assoc]
    simp only [← map_add]
    congr 2
    ext i
    have h := hpar (i + 1)
    simp only [Int.even_iff] at h
    simp only [Pi.add_apply]
    rcases Int.emod_two_eq_zero_or_one (ω (i + 1)) with h₁ | h₁ <;>
      rcases Int.emod_two_eq_zero_or_one (ω' (i + 1)) with h₂ | h₂ <;>
      simp [h₁, h₂] at h ⊢ <;> omega

end GL2Weight

namespace GL2WeightClass

open GL2Weight

/-! ### The translation map on classes -/

/-- The translation map `t_λ(ω)` for `x` the class of `λ`; it does not depend on the choice of
`λ`. See `TauCeti.GL2Weight.translate` for the formula. -/
def translate (x : GL2WeightClass p f) (ω : ZMod f → ℤ) : GL2WeightClass p f :=
  QuotientAddGroup.liftPeriodic _ (fun l ↦ toClass p (l.translate p ω)) (fun l z hz ↦ by
    obtain ⟨c, rfl⟩ := mem_frobeniusCentral_iff.1 hz
    rw [l.translate_add_central, eq_comm]
    exact toClass_eq_toClass_iff.2 ⟨c, rfl⟩) x

theorem translate_toClass (l : GL2Weight f) (ω : ZMod f → ℤ) :
    (toClass p l).translate ω = toClass p (l.translate p ω) := by
  simp [translate, toClass_def]

@[simp]
theorem translate_zero (x : GL2WeightClass p f) : x.translate 0 = x := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  rw [translate_toClass, GL2Weight.translate_zero]

/-- The translation map commutes with twisting by powers of the determinant. -/
theorem translate_add_central (x : GL2WeightClass p f) (c ω : ZMod f → ℤ) :
    (x + toClass p (central f c)).translate ω = x.translate ω + toClass p (central f c) := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  simp only [← map_add, translate_toClass, GL2Weight.translate_add_central]

/-- Moving the origin by the element `(nᵢ, -nᵢ)` of the root lattice translates the coordinates by
`2n`. -/
theorem translate_add_rootLift (x : GL2WeightClass p f) (n ω : ZMod f → ℤ) :
    (x + toClass p (rootLift f n)).translate ω = x.translate (ω + 2 • n) := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  simp only [← map_add, translate_toClass, GL2Weight.translate_add_rootLift]

/-- **Change of origin**: the coordinates based at `x.translate ω` are those based at `x`, up to
the automorphism `TauCeti.extensionGraphOriginChange ω` of the extension graph. -/
theorem translate_translate (x : GL2WeightClass p f) (ω ω' : ZMod f → ℤ) :
    (x.translate ω).translate ω' = x.translate (extensionGraphOriginChange ω ω') := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  simp only [translate_toClass]
  exact toClass_eq_toClass_iff.2 ⟨_, l.translate_extensionGraphOriginChange ω ω'⟩

/-- The root coordinate of `x.translate ω` is `rᵢ + ωᵢ` or its reflection `p - 2 - (rᵢ + ωᵢ)`,
according to the parity of `ωᵢ₊₁`. -/
theorem rootCoord_translate (x : GL2WeightClass p f) (ω : ZMod f → ℤ) (i : ZMod f) :
    rootCoord p f (x.translate ω) i =
      if Even (ω (i + 1)) then rootCoord p f x i + ω i else p - 2 - (rootCoord p f x i + ω i) := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  simp only [translate_toClass, rootCoord_toClass, l.rootCoord_translate]

/-! ### The domain of regular translates -/

/-- The points `ω` with `0 ≤ rᵢ + ωᵢ ≤ p - 2` for all `i`, where `r` is the root coordinate of
`x`. -/
def translateDomain (x : GL2WeightClass p f) : Set (ZMod f → ℤ) :=
  {ω | ∀ i, 0 ≤ rootCoord p f x i + ω i ∧ rootCoord p f x i + ω i ≤ p - 2}

variable {M N : ℕ} {x : GL2WeightClass p f} {ω : ZMod f → ℤ}

@[simp]
theorem mem_translateDomain_iff :
    ω ∈ x.translateDomain ↔
      ∀ i, 0 ≤ rootCoord p f x i + ω i ∧ rootCoord p f x i + ω i ≤ p - 2 := Iff.rfl

/-- The depth of `x.translate ω` is read off from `r + ω`, where `r` is the root coordinate of
`x`. -/
theorem isDeep_translate_iff :
    (x.translate ω).IsDeep N ↔
      ∀ i, (N : ℤ) ≤ rootCoord p f x i + ω i ∧ rootCoord p f x i + ω i ≤ p - N - 2 := by
  rw [isDeep_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rootCoord_translate]
  split_ifs <;> omega

/-- The translate of `x` by `ω` is regular exactly when `ω` lies in `x.translateDomain`. -/
@[simp]
theorem isRegular_translate_iff : (x.translate ω).IsRegular ↔ ω ∈ x.translateDomain := by
  simp [← isDeep_zero_iff, isDeep_translate_iff, mem_translateDomain_iff]

/-- Translation by `ω` with `|ωᵢ| ≤ N` lowers the depth by at most `N`. -/
theorem IsDeep.translate (hx : x.IsDeep (M + N)) (hω : ∀ i, |ω i| ≤ N) :
    (x.translate ω).IsDeep M := by
  refine isDeep_translate_iff.2 fun i ↦ ?_
  have h := isDeep_iff.1 hx i
  have h' := abs_le.1 (hω i)
  push_cast at h
  omega

/-- The domain of an `N`-deep class contains every `ω` with `|ωᵢ| ≤ N`. -/
theorem IsDeep.mem_translateDomain (hx : x.IsDeep N) (hω : ∀ i, |ω i| ≤ N) :
    ω ∈ x.translateDomain := by
  rw [← isRegular_translate_iff, ← isDeep_zero_iff]
  exact IsDeep.translate (by rwa [zero_add]) hω

/-- Change of origin matches the domains. -/
theorem extensionGraphOriginChange_mem_translateDomain_iff {ω' : ZMod f → ℤ} :
    extensionGraphOriginChange ω ω' ∈ x.translateDomain ↔ ω' ∈ (x.translate ω).translateDomain := by
  rw [← isRegular_translate_iff, ← isRegular_translate_iff, translate_translate]

/-! ### Injectivity and image -/

/-- Translation preserves the central character. -/
@[simp]
theorem centralChar_translate (x : GL2WeightClass p f) (ω : ZMod f → ℤ) :
    centralChar p f (x.translate ω) = centralChar p f x := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  rw [translate_toClass, eq_comm]
  exact centralChar_toClass_eq_iff.2 ⟨_, l.centralCoord_translate ω⟩

/-- For `p ≠ 1` the translation map is injective. -/
theorem translate_injective (hp : p ≠ 1) (x : GL2WeightClass p f) :
    Function.Injective x.translate := by
  obtain ⟨l, rfl⟩ := toClass_surjective x
  intro ω ω' h
  -- Comparing central coordinates shows that `ω` and `ω'` have the same parities.
  have hpar (i) : ω i % 2 = ω' i % 2 := by
    simp only [translate_toClass] at h
    obtain ⟨c, hc⟩ := toClass_eq_toClass_iff.1 h
    have hc' := congrArg (centralCoord f) hc
    rw [map_add, centralCoord_translate, centralCoord_translate, centralCoord_central, add_assoc,
      ← map_add, ← map_add] at hc'
    have := congrFun (mulSubShift_injective hp (add_left_cancel hc')) (i - 1)
    simp only [Pi.add_apply, sub_add_cancel] at this
    omega
  -- The same branch of the root coordinate then applies to both.
  ext i
  have hr := congrFun (congrArg (rootCoord p f) h) i
  have he : Even (ω (i + 1)) ↔ Even (ω' (i + 1)) := by
    rw [Int.even_iff, Int.even_iff, hpar]
  simp only [rootCoord_translate, he] at hr
  split_ifs at hr <;> omega

/-- The classes `x.translate ω` are those with the same central character as `x`. -/
theorem range_translate (x : GL2WeightClass p f) :
    Set.range x.translate = {y | centralChar p f y = centralChar p f x} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 (centralChar_translate x)) fun y hy ↦ ?_
  obtain ⟨l, rfl⟩ := toClass_surjective x
  obtain ⟨m, rfl⟩ := toClass_surjective y
  obtain ⟨c, hc⟩ := centralChar_toClass_eq_iff.1 (Eq.symm hy)
  -- The parity of `ωᵢ₊₁` has to be that of `cᵢ`; the root coordinate of `m` then determines `ω`.
  let ω : ZMod f → ℤ := fun i ↦
    if Even (c i) then GL2Weight.rootCoord f m i - GL2Weight.rootCoord f l i
    else p - 2 - GL2Weight.rootCoord f m i - GL2Weight.rootCoord f l i
  have hω (i) : ω i % 2 = c (i - 1) % 2 := by
    have h := congrFun hc i
    simp only [centralCoord_apply, Pi.add_apply, mulSubShift_apply] at h
    have h' := congrArg Even h
    simp only [Int.even_add, Int.even_sub, Int.even_mul, eq_iff_iff] at h'
    suffices Even (ω i) ↔ Even (c (i - 1)) by
      rw [Int.even_iff, Int.even_iff] at this
      omega
    simp only [ω, GL2Weight.rootCoord_apply]
    split_ifs with hci <;> simp only [Int.even_sub, hci, even_two] at h' ⊢ <;> tauto
  refine ⟨ω, ?_⟩
  rw [translate_toClass, toClass_eq_toClass_iff]
  refine ⟨fun i ↦ (c i + ω (i + 1) % 2) / 2,
    eq_of_rootCoord_eq_of_centralCoord_eq ?_ ?_⟩
  · rw [map_add, rootCoord_central, add_zero]
    ext i
    have he : Even (ω (i + 1)) ↔ Even (c i) := by
      rw [Int.even_iff, Int.even_iff, hω, add_sub_cancel_right]
    rw [GL2Weight.rootCoord_translate]
    simp only [he, ω]
    split_ifs <;> ring
  · have hd : centralCoord f (central f (mulSubShift p f fun i ↦ (c i + ω (i + 1) % 2) / 2)) =
        mulSubShift p f fun i ↦ c i + ω (i + 1) % 2 := by
      rw [centralCoord_central, ← map_add]
      congr 1
      ext i
      have := hω (i + 1)
      rw [add_sub_cancel_right] at this
      simp only [Pi.add_apply]
      omega
    rw [map_add, centralCoord_translate, hd, hc, add_assoc, ← map_add]
    congr 2
    ext i
    simp

/-- The translation map carries `x.translateDomain` onto the regular classes with the same central
character as `x`. -/
theorem image_translateDomain (x : GL2WeightClass p f) :
    x.translate '' x.translateDomain =
      {y | y.IsRegular ∧ centralChar p f y = centralChar p f x} := by
  have h : x.translateDomain = x.translate ⁻¹' {y | y.IsRegular} :=
    Set.ext fun _ ↦ isRegular_translate_iff.symm
  rw [h, Set.image_preimage_eq_inter_range, range_translate, Set.ofPred_and]

end GL2WeightClass

/-! ### Vectors with entries in `{0, 1}` -/

/-- The vectors in `ℤ^{ℤ/f}` with entries in `{0, 1}`. For `f ≠ 0` they are the sums of distinct
unit vectors, see `TauCeti.extensionGraphBox_eq_range`. -/
def extensionGraphBox (f : ℕ) : Set (ZMod f → ℤ) := {ω | ∀ i, ω i = 0 ∨ ω i = 1}

@[simp]
theorem mem_extensionGraphBox_iff {ω : ZMod f → ℤ} :
    ω ∈ extensionGraphBox f ↔ ∀ i, ω i = 0 ∨ ω i = 1 := Iff.rfl

/-- For `f ≠ 0` the points of `TauCeti.extensionGraphBox f` are the sums `∑ i ∈ A, ηᵢ` of unit
vectors over the subsets `A` of `ℤ/f`. -/
theorem extensionGraphBox_eq_range (f : ℕ) [NeZero f] :
    extensionGraphBox f =
      Set.range fun A : Finset (ZMod f) ↦ ∑ i ∈ A, (Pi.single i 1 : ZMod f → ℤ) := by
  ext ω
  constructor
  · intro h
    refine ⟨Finset.univ.filter (ω · = 1), funext fun i ↦ ?_⟩
    rcases mem_extensionGraphBox_iff.1 h i with hi | hi <;>
      simp [Finset.sum_apply, Pi.single_apply, hi]
  · rintro ⟨A, rfl⟩
    refine mem_extensionGraphBox_iff.2 fun i ↦ ?_
    by_cases hi : i ∈ A <;> simp [Finset.sum_apply, Pi.single_apply, hi]

/-- If `x` is `1`-deep, then its domain contains every vector obtained from one with entries in
`{0, 1}` by changing signs of coordinates. -/
theorem GL2WeightClass.IsDeep.units_mul_mem_translateDomain {x : GL2WeightClass p f}
    (hx : x.IsDeep 1) (s : ZMod f → ℤˣ) {ω : ZMod f → ℤ} (hω : ω ∈ extensionGraphBox f) :
    (fun i ↦ (s i : ℤ) * ω i) ∈ x.translateDomain :=
  hx.mem_translateDomain fun i ↦ by
    rcases mem_extensionGraphBox_iff.1 hω i with h | h <;>
      simp [h, Int.isUnit_iff_abs_eq.1 (s i).isUnit]

end TauCeti
