/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.LeftRight

/-!
# Left and right limits along a set

For a function `f` on a linear order `X` and a set `s` of points of `X`,
`Function.leftLimWithin f s` sends `a` to the limit of `f x` as `x ∈ s` tends to `a` with `x < a`,
and `Function.rightLimWithin f s` sends `a` to the limit as `x ∈ s` tends to `a` with `a < x`. As
for Mathlib's `Function.leftLim` and `Function.rightLim`, which are the case `s = univ`, the value
at `a` is `f a` when `a` is not an accumulation point of `s` from that side, or when the limit does
not exist.

These functions regularize a path which is only known to behave well along a countable dense set `s`
of times. If `f` takes its values in a regular space and has one-sided limits along `s` at every
point, and `s` is dense and contains the points isolated on the right, then
`Function.rightLimWithin f s` is càdlàg. This is how the càdlàg modification of a martingale is
constructed. The order need not be densely ordered: points isolated on one side are allowed, and at
a point isolated on the right the right limit is the value of `f`.

All the results on the limits and the continuity of the regularized functions assume that the
codomain is a regular space. The identities for iterated one-sided limits,
`TauCeti.leftLimWithin_leftLimWithin` and `TauCeti.leftLimWithin_rightLimWithin`, assume that it is
T3.

## Main definitions

* `Function.leftLimWithin f s`, `Function.rightLimWithin f s`: the one-sided limits of `f` along
  `s`.

## Main results

* `TauCeti.leftLimWithin_def`, `TauCeti.tendsto_leftLimWithin_of_tendsto`,
  `Filter.Tendsto.leftLimWithin_eq`, `TauCeti.leftLimWithin_eq_of_eq_bot` and
  `TauCeti.leftLimWithin_eq_of_not_tendsto`: the characterization of `leftLimWithin`.
* `Filter.Tendsto.leftLimWithin_nhdsLT_of_dense`: let `f` tend to `y` on the left of `a` along a
  dense set `s`. Suppose that, at the points close to `a` on its left, `f` has a left limit along
  `s`, and that `s` contains those of these points which are isolated on the left. Then
  `leftLimWithin f s` tends to `y` on the left of `a`, along all points.
* `Filter.Tendsto.rightLimWithin_nhdsLT_of_dense`: the same for `rightLimWithin f s`, if at the
  points close to `a` on its left `f` has a right limit along `s`, and `s` contains those which are
  isolated on the right.
* `Dense.continuousWithinAt_rightLimWithin_Ici`: right continuity of `rightLimWithin f s` at `a`,
  if `s` is dense and contains the points isolated on the right close to `a` on its right, and `f`
  has a right limit along `s` at `a` and at the points close to `a` on its right.
* `Dense.isCadlag_rightLimWithin`: `rightLimWithin f s` is càdlàg, if `s` is dense and contains the
  points isolated on the right, and `f` has one-sided limits along `s` at every point.

Every statement except the last one, on càdlàg functions, has a mirror image, with left and right
exchanged.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/LeftLimWithin.lean` by Rémy Degenne, declarations `leftLimWithin`,
`rightLimWithin` and the lemmas on them for a general codomain. That file follows Mathlib's
`Mathlib/Topology/Order/LeftRightLim.lean`, by Sébastien Gouëzel.
-/

public section

open Filter Function Set TauCeti
open scoped Topology

variable {X Y : Type*} [LinearOrder X] [TopologicalSpace Y] {f : X → Y} {s : Set X} {a : X} {y : Y}

/-- The limit of `f` strictly to the left of `a` along the set `s`, for the order topology on `X`.
If `a` is not an accumulation point of `s` from the left, or if `f` has no limit there, this is
`f a`. For `s = univ` it is `Function.leftLim f a`. -/
@[to_dual /-- The limit of `f` strictly to the right of `a` along the set `s`, for the order
topology on `X`. If `a` is not an accumulation point of `s` from the right, or if `f` has no limit
there, this is `f a`. For `s = univ` it is `Function.rightLim f a`. -/]
noncomputable def Function.leftLimWithin (f : X → Y) (s : Set X) (a : X) : Y := by
  classical
  haveI : Nonempty Y := ⟨f a⟩
  letI : TopologicalSpace X := Preorder.topology X
  exact if 𝓝[s ∩ Iio a] a = ⊥ ∨ ¬∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y) then f a else
    limUnder (𝓝[s ∩ Iio a] a) f

@[to_dual (attr := simp)]
theorem TauCeti.leftLimWithin_univ (f : X → Y) : leftLimWithin f univ = leftLim f := by
  ext a
  rw [leftLimWithin, leftLim, univ_inter]

section Characterization

variable [TopologicalSpace X] [OrderTopology X]

open Classical in
/-- The definition of `Function.leftLimWithin`, for any order topology on `X`. It determines the
value even when the codomain is not Hausdorff and the limit is a choice. -/
@[to_dual /-- The definition of `Function.rightLimWithin`, for any order topology on `X`. It
determines the value even when the codomain is not Hausdorff and the limit is a choice. -/]
theorem TauCeti.leftLimWithin_def (f : X → Y) (s : Set X) (a : X) :
    leftLimWithin f s a =
      haveI : Nonempty Y := ⟨f a⟩
      if 𝓝[s ∩ Iio a] a = ⊥ ∨ ¬∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y) then f a else
        limUnder (𝓝[s ∩ Iio a] a) f := by
  rw [‹OrderTopology X›.topology_eq_generate_intervals]
  rfl

@[to_dual]
theorem Filter.Tendsto.leftLimWithin_eq [T2Space Y] [h : (𝓝[s ∩ Iio a] a).NeBot]
    (h' : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) : leftLimWithin f s a = y := by
  have h'' : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y) := ⟨y, h'⟩
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h h' h''
  simp only [leftLimWithin, neBot_iff.mp h, h'', not_true, or_self_iff, ite_false]
  exact lim_eq h'

@[to_dual rightLimWithin_eq_of_eq_bot]
theorem TauCeti.leftLimWithin_eq_of_eq_bot (f : X → Y) (h : 𝓝[s ∩ Iio a] a = ⊥) :
    leftLimWithin f s a = f a := by
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h
  simp [leftLimWithin, h]

/-- At a point isolated on the left, the left limit along any set is the value of the function. -/
@[to_dual rightLimWithin_eq_of_nhdsGT_eq_bot
/-- At a point isolated on the right, the right limit along any set is the value of the
function. -/]
theorem TauCeti.leftLimWithin_eq_of_nhdsLT_eq_bot (f : X → Y) (s : Set X) (h : 𝓝[<] a = ⊥) :
    leftLimWithin f s a = f a :=
  leftLimWithin_eq_of_eq_bot f (eq_bot_mono (nhdsWithin_mono _ inter_subset_right) h)

@[to_dual]
theorem TauCeti.leftLimWithin_eq_of_not_tendsto (f : X → Y)
    (h : ¬∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) : leftLimWithin f s a = f a := by
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h
  simp [leftLimWithin, h]

@[to_dual]
theorem TauCeti.tendsto_leftLimWithin_of_tendsto (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 (leftLimWithin f s a)) := by
  rcases eq_or_neBot (𝓝[s ∩ Iio a] a) with h' | h'
  · simp [h']
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h h' ⊢
  simp only [leftLimWithin, neBot_iff.1 h', h, not_true_eq_false, or_self, ↓reduceIte]
  exact tendsto_nhds_limUnder h

@[to_dual]
theorem ContinuousWithinAt.leftLimWithin_eq [T2Space Y]
    (hf : ContinuousWithinAt f (s ∩ Iio a) a) : leftLimWithin f s a = f a := by
  rcases eq_or_neBot (𝓝[s ∩ Iio a] a) with h | h
  · exact leftLimWithin_eq_of_eq_bot f h
  · exact hf.tendsto.leftLimWithin_eq

@[to_dual]
theorem IsLeftContinuous.leftLimWithin_eq [T2Space Y] (hf : IsLeftContinuous f) (s : Set X) :
    leftLimWithin f s = f :=
  funext fun a ↦ ((hf a).mono inter_subset_right).leftLimWithin_eq

end Characterization

@[to_dual]
theorem IsBot.leftLimWithin_eq (ha : IsBot a) : leftLimWithin f s a = f a := by
  let : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  apply leftLimWithin_eq_of_nhdsLT_eq_bot
  simp [ha.isMin.Iio_eq]

section Regularization

variable [TopologicalSpace X] [OrderTopology X]

/-- If `f` maps the points of `s` in the interval `(u, v)` into a closed set `V`, then so does
`leftLimWithin f s`, at each point `c` of the interval at which it is a limit of values of `f`. -/
@[to_dual /-- If `f` maps the points of `s` in the interval `(v, u)` into a closed set `V`, then so
does `rightLimWithin f s`, at each point `c` of the interval at which it is a limit of values of
`f`. -/]
private theorem leftLimWithin_mem {V : Set Y} (hV : IsClosed V) {u v c : X} (huc : u < c)
    (hcv : c < v) (hf : ∀ x ∈ s, u < x → x < v → f x ∈ V)
    (hc : c ∉ s → (𝓝[s ∩ Iio c] c).NeBot ∧ ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)) :
    leftLimWithin f s c ∈ V := by
  by_cases h : (𝓝[s ∩ Iio c] c).NeBot ∧ ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)
  · have := h.1
    refine hV.mem_of_tendsto (tendsto_leftLimWithin_of_tendsto h.2) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds huc)]
      with x hx hux
    exact hf x hx.1 hux (lt_trans hx.2 hcv)
  · have hcs : c ∈ s := by_contra fun hcs ↦ h (hc hcs)
    have heq : leftLimWithin f s c = f c := by
      rcases not_and_or.1 h with h | h
      · exact leftLimWithin_eq_of_eq_bot f (not_neBot.1 h)
      · exact leftLimWithin_eq_of_not_tendsto f h
    exact heq ▸ hf c hcs huc hcv

/-- If `f`, with values in a regular space, tends to `y` on the left of `a` along `s`, then so does
`leftLimWithin f s`. -/
@[to_dual /-- If `f`, with values in a regular space, tends to `y` on the right of `a` along `s`,
then so does `rightLimWithin f s`. -/]
theorem Filter.Tendsto.leftLimWithin_nhdsWithin_inter_Iio [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto (leftLimWithin f s) (𝓝[s ∩ Iio a] a) (𝓝 y) :=
  h.nhdsWithin_inter_Iio_of_forall_isClosed (P := (· ∈ s))
    (fun _ hV _ _ huc hca hf hc ↦ leftLimWithin_mem hV huc hca hf (absurd hc))
    (eventually_nhdsWithin_of_forall fun _ hc ↦ hc.1)

/-- If `f`, with values in a regular space, tends to `y` on the left of `a` along `s`, then so does
`rightLimWithin f s`. -/
@[to_dual /-- If `f`, with values in a regular space, tends to `y` on the right of `a` along `s`,
then so does `leftLimWithin f s`. -/]
theorem Filter.Tendsto.rightLimWithin_nhdsWithin_inter_Iio [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto (rightLimWithin f s) (𝓝[s ∩ Iio a] a) (𝓝 y) :=
  h.nhdsWithin_inter_Iio_of_forall_isClosed (P := (· ∈ s))
    (fun _ hV _ _ huc hca hf hc ↦
      rightLimWithin_mem hV hca huc (fun x hx hxa hux ↦ hf x hx hux hxa) (absurd hc))
    (eventually_nhdsWithin_of_forall fun _ hc ↦ hc.1)

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the left, and suppose that `f`, with values in a regular space, has a left limit along `s` at the
points close to `a` on its left. If `f` tends to `y` on the left of `a` along `s`, then
`leftLimWithin f s` tends to `y` on the left of `a`, along all points and not only those of `s`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the right, and suppose that `f`, with values in a regular space, has a right limit along
`s` at the points close to `a` on its right. If `f` tends to `y` on the right of `a` along `s`, then
`rightLimWithin f s` tends to `y` on the right of `a`, along all points and not only those of
`s`. -/]
theorem Filter.Tendsto.leftLimWithin_nhdsLT_of_dense [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z)) :
    Tendsto (leftLimWithin f s) (𝓝[<] a) (𝓝 y) := by
  rw [← univ_inter (Iio a)] at hs' hlim ⊢
  refine h.nhdsWithin_inter_Iio_of_forall_isClosed
    (P := fun c ↦ (𝓝[<] c = ⊥ → c ∈ s) ∧ ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z))
    (fun _ hV _ c huc hca hf hc ↦ leftLimWithin_mem hV huc hca hf fun hcs ↦ ⟨?_, hc.2⟩)
    (hs'.and hlim)
  have : (𝓝[<] c).NeBot := ⟨mt hc.1 hcs⟩
  exact hs.nhdsWithin_inter_Iio_neBot

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the right, and suppose that `f`, with values in a regular space, has a right limit along `s` at the
points close to `a` on its left. If `f` tends to `y` on the left of `a` along `s`, then
`rightLimWithin f s` tends to `y` on the left of `a`, along all points and not only those of `s`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the left, and suppose that `f`, with values in a regular space, has a left limit along
`s` at the points close to `a` on its right. If `f` tends to `y` on the right of `a` along `s`, then
`leftLimWithin f s` tends to `y` on the right of `a`, along all points and not only those of
`s`. -/]
theorem Filter.Tendsto.rightLimWithin_nhdsLT_of_dense [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[>] c = ⊥ → c ∈ s)
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 z)) :
    Tendsto (rightLimWithin f s) (𝓝[<] a) (𝓝 y) := by
  rw [← univ_inter (Iio a)] at hs' hlim ⊢
  refine h.nhdsWithin_inter_Iio_of_forall_isClosed
    (P := fun c ↦ (𝓝[>] c = ⊥ → c ∈ s) ∧ ∃ z, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 z))
    (fun _ hV _ c huc hca hf hc ↦ rightLimWithin_mem hV hca huc
      (fun x hx hxa hux ↦ hf x hx hux hxa) fun hcs ↦ ⟨?_, hc.2⟩) (hs'.and hlim)
  have : (𝓝[>] c).NeBot := ⟨mt hc.1 hcs⟩
  exact hs.nhdsWithin_inter_Ioi_neBot

/-- If `f`, with values in a regular space, has a left limit at `a` along `s`, then
`leftLimWithin f s` is continuous from the left at `a` along `s`. No density is needed. -/
@[to_dual /-- If `f`, with values in a regular space, has a right limit at `a` along `s`, then
`rightLimWithin f s` is continuous from the right at `a` along `s`. No density is needed. -/]
theorem TauCeti.continuousWithinAt_leftLimWithin_inter_Iic [RegularSpace Y]
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    ContinuousWithinAt (leftLimWithin f s) (s ∩ Iic a) a := by
  have hcont : ContinuousWithinAt (leftLimWithin f s) (s ∩ Iio a) a :=
    (tendsto_leftLimWithin_of_tendsto h).leftLimWithin_nhdsWithin_inter_Iio
  refine (continuousWithinAt_insert_self.2 hcont).mono fun x hx ↦ ?_
  exact (eq_or_lt_of_le hx.2).imp id fun hxa ↦ ⟨hx.1, hxa⟩

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the left. If `f`, with values in a regular space, has a left limit along `s` at `a` and at the
points close to `a` on its left, then `leftLimWithin f s` is continuous from the left at `a`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the right. If `f`, with values in a regular space, has a right limit along `s` at `a`
and at the points close to `a` on its right, then `rightLimWithin f s` is continuous from the right
at `a`. -/]
theorem Dense.continuousWithinAt_leftLimWithin_Iic [RegularSpace Y] (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y))
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z)) :
    ContinuousWithinAt (leftLimWithin f s) (Iic a) a :=
  continuousWithinAt_Iio_iff_Iic.1
    ((tendsto_leftLimWithin_of_tendsto h).leftLimWithin_nhdsLT_of_dense hs hs' hlim)

/-- For a function with values in a T3 space, regularizing twice from the left along the same set
changes nothing, at the points where the left limit along the set exists. -/
@[to_dual /-- For a function with values in a T3 space, regularizing twice from the right along the
same set changes nothing, at the points where the right limit along the set exists. -/]
theorem TauCeti.leftLimWithin_leftLimWithin [T3Space Y]
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    leftLimWithin (leftLimWithin f s) s a = leftLimWithin f s a :=
  ((continuousWithinAt_leftLimWithin_inter_Iic h).mono
    (inter_subset_inter_right s Iio_subset_Iic_self)).leftLimWithin_eq

/-- Let `f` take its values in a T3 space. At a point `a` which `s` accumulates at from the left,
and at which `f` has a left limit along `s`, the function `rightLimWithin f s` has the same left
limit along `s` as `f`. -/
@[to_dual /-- Let `f` take its values in a T3 space. At a point `a` which `s` accumulates at from
the right, and at which `f` has a right limit along `s`, the function `leftLimWithin f s` has the
same right limit along `s` as `f`. -/]
theorem TauCeti.leftLimWithin_rightLimWithin [T3Space Y] [(𝓝[s ∩ Iio a] a).NeBot]
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    leftLimWithin (rightLimWithin f s) s a = leftLimWithin f s a :=
  (tendsto_leftLimWithin_of_tendsto h).rightLimWithin_nhdsWithin_inter_Iio.leftLimWithin_eq

/-- **Càdlàg regularization along a dense set.** Let `s` be a dense set which contains the points
isolated on the right. If `f`, with values in a regular space, has one-sided limits along `s` at
every point, then the function `rightLimWithin f s` of its right limits is càdlàg. -/
theorem Dense.isCadlag_rightLimWithin [RegularSpace Y] (hs : Dense s)
    (hs' : ∀ c, 𝓝[>] c = ⊥ → c ∈ s)
    (hright : ∀ c, ∃ y, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 y))
    (hleft : ∀ c, ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)) :
    IsCadlag (rightLimWithin f s) where
  isRightContinuous a := (hs.continuousWithinAt_rightLimWithin_Ici (.of_forall hs')
    (hright a) (.of_forall hright)).mono Ioi_subset_Ici_self
  tendsto_nhdsLT a := (hleft a).imp fun _ hy ↦
    hy.rightLimWithin_nhdsLT_of_dense hs (.of_forall hs') (.of_forall hright)

end Regularization
